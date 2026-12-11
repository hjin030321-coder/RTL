"""Bounded native egglog equality saturation for explicitly sized word IR.

Each width is a separate egglog equality sort. Rules never cross extension or
truncation boundaries, and factoring is contraction-only. Native snapshots are
accepted after each whole round: the node budget is a snapshot cap, not a hard
in-round memory limit. Cost proxies are experiments, not mapped PPA estimates.
"""
from collections import Counter, defaultdict
from dataclasses import replace
from functools import lru_cache
from itertools import product
import hashlib
import json
from math import ceil, log2

from word_ir_v5 import Expr, Output, Program


def _local_cost(e):
    if e.op in ('input', 'const', 'slice', 'zext', 'sext', 'concat'):
        return 0, 0
    if e.op == 'mul':
        return e.width * e.width, max(1, 2 * ceil(log2(e.width + 1)))
    if e.op in ('add', 'sub'):
        return e.width, max(1, ceil(log2(e.width + 1)))
    if e.op in ('shl', 'lshr', 'ashr'):
        return e.width * max(1, ceil(log2(e.width))), max(1, ceil(log2(e.width)))
    return e.width, 1


def _metrics(expressions):
    nodes, arrival = set(), {}

    def visit(e):
        if e in arrival:
            return arrival[e]
        nodes.add(e)
        arrival[e] = max((visit(a) for a in e.args), default=0) + _local_cost(e)[1]
        return arrival[e]

    depth = max((visit(e) for e in expressions), default=0)
    operations = [e for e in nodes if e.op not in ('input', 'const')]
    return nodes, dict(area=sum(_local_cost(e)[0] for e in nodes), depth=depth,
                      nodes=len(nodes), op_nodes=len(operations),
                      mul_nodes=sum(e.op == 'mul' for e in nodes),
                      op_counts=dict(sorted(Counter(e.op for e in operations).items())))


def proxy(program):
    """Count structurally identical shared subexpressions once across outputs."""
    program.validate()
    return _metrics(o.expr for o in program.outputs)[1]


def peephole(program):
    """One bottom-up common-factor pass; deliberately independent of egglog."""
    program.validate()
    memo = {}

    def visit(e):
        if e in memo:
            return memo[e]
        result = replace(e, args=tuple(visit(a) for a in e.args))
        if result.op in ('add', 'sub') and all(a.op == 'mul' for a in result.args):
            left, right = result.args
            for i, j in product(range(2), repeat=2):
                if left.args[i] == right.args[j]:
                    rest = Expr(result.op, result.width, (left.args[1-i], right.args[1-j]))
                    result = Expr('mul', result.width, (rest, left.args[i]))
                    break
        memo[e] = result
        return result

    return Program(program.inputs, tuple(replace(o, expr=visit(o.expr)) for o in program.outputs)).validate()


class _Language:
    def __init__(self, program):
        self.program = program
        self.definitions = {}
        self.signatures = {}
        self.seeds = {}
        self.widths = set()
        self.output_seeds = [self.seed(o.expr) for o in program.outputs]
        # Rules refer to these constructors even if a source never uses them.
        for width in sorted(self.widths):
            for op in ('add', 'sub', 'mul'):
                self.constructor(op, width, (width, width))
            self.constructor('const', width, (), value=0)
            self.constructor('const', width, (), value=1)

    def constructor(self, op, width, args, value=None, name=None):
        key = (op, width, args, value, name)
        if key not in self.signatures:
            tag = f'V5N{len(self.signatures)}'
            self.signatures[key] = tag
            self.definitions[tag] = dict(op=op, width=width, args=list(args), value=value, name=name)
        return self.signatures[key]

    def seed(self, e):
        if e not in self.seeds:
            self.widths.add(e.width)
            children = [self.seed(a) for a in e.args]
            tag = self.constructor(e.op, e.width, tuple(a.width for a in e.args), e.value, e.name)
            self.seeds[e] = (f'$v5seed{len(self.seeds)}', tag, children)
        return self.seeds[e][0]

    def declarations(self):
        text = [f'(sort W{w})' for w in sorted(self.widths)]
        text += ['(sort V5Marker)']
        for name, d in self.definitions.items():
            args = ' '.join(f'W{w}' for w in d['args'])
            text.append(f'(constructor {name} ({args}) W{d["width"]})')
        for w in sorted(self.widths):
            text.append(f'(constructor V5Anchor{w} (i64 W{w}) V5Marker)')
        return text

    def rules(self):
        text = []
        for w in sorted(self.widths):
            add, sub, mul = (self.constructor(op, w, (w, w)) for op in ('add', 'sub', 'mul'))
            zero = f'({self.constructor("const", w, (), value=0)})'
            one = f'({self.constructor("const", w, (), value=1)})'

            def rule(left, right):
                text.append(f'(rewrite {left} {right})')

            for op in (add, mul):
                rule(f'({op} a b)', f'({op} b a)')
                rule(f'({op} ({op} a b) c)', f'({op} a ({op} b c))')
                rule(f'({op} a ({op} b c))', f'({op} ({op} a b) c)')
            for op in (add, sub):
                for left in ('a c', 'c a'):
                    for right in ('b c', 'c b'):
                        rule(f'({op} ({mul} {left}) ({mul} {right}))', f'({mul} ({op} a b) c)')
            rule(f'({add} ({add} ({add} a b) c) d)', f'({add} ({add} a b) ({add} c d))')
            rule(f'({add} a {zero})', 'a')
            rule(f'({add} {zero} a)', 'a')
            rule(f'({sub} a {zero})', 'a')
            rule(f'({sub} a a)', zero)
            for left, right in (('a', zero), (zero, 'a')):
                rule(f'({mul} {left} {right})', zero)
            for left, right in (('a', one), (one, 'a')):
                rule(f'({mul} {left} {right})', 'a')
        return text

    def source(self):
        text = [f'(let {name} ({tag}{"".join(" " + c for c in children)}))'
                for name, tag, children in self.seeds.values()]
        text += [f'(let $v5out{i} (V5Anchor{o.width} {i} {root}))'
                 for i, (o, root) in enumerate(zip(self.program.outputs, self.output_seeds))]
        return text


def _snapshot(engine):
    return json.loads(engine.serialize([]).to_json())['nodes']


def _nodes_and_roots(snapshot, definitions):
    nodes, roots = [], {}
    for entry in snapshot.values():
        if entry['op'] in definitions:
            nodes.append((entry['eclass'], entry['op'], tuple(snapshot[c]['eclass'] for c in entry['children'])))
        elif entry['op'].startswith('V5Anchor'):
            index, root = (snapshot[c] for c in entry['children'])
            roots[int(index['op'])] = root['eclass']
    return sorted(nodes), [roots[i] for i in range(len(roots))]


def check_word_membership_v5(program, snapshot):
    """Replay expression membership in a saved native e-graph, without egglog.

This is a structural provenance check, not a proof that registered rewrites are
sound. The caller still requires independent original-RTL CEC and must bind
the snapshot to the worker artifact hash. An external auditor should reproduce
the matching logic instead of treating this function as a proof oracle.
"""
    program.validate()
    if snapshot.get('schema') != 'word-egraph-v5':
        raise ValueError('unknown native word e-graph schema')
    definitions, nodes, roots = snapshot['constructors'], snapshot['nodes'], snapshot['roots']
    if len(roots) != len(program.outputs):
        raise ValueError('native output root count differs from program')
    class_widths, index = {}, {}

    def signature(definition):
        return (definition['op'], definition['width'], tuple(definition['args']),
                definition.get('value'), definition.get('name'))

    for entry in nodes.values():
        if entry['op'] not in definitions:
            continue
        width = definitions[entry['op']]['width']
        previous = class_widths.setdefault(entry['eclass'], width)
        if previous != width:
            raise ValueError('native eclass merges different widths')
    for entry in nodes.values():
        if entry['op'] not in definitions:
            continue
        definition = definitions[entry['op']]
        children = tuple(nodes[child]['eclass'] for child in entry['children'])
        if (len(children) != len(definition['args']) or
                any(class_widths.get(child) != width for child, width in zip(children, definition['args']))):
            raise ValueError('native constructor has incompatible child widths')
        key = (signature(definition), children)
        if key in index and index[key] != entry['eclass']:
            raise ValueError('native constructor congruence is inconsistent')
        index[key] = entry['eclass']
    memo = {}

    def match(e):
        if e not in memo:
            children = tuple(match(a) for a in e.args)
            descriptor = (e.op, e.width, tuple(a.width for a in e.args), e.value, e.name)
            key = (descriptor, children)
            if key not in index:
                raise ValueError(f'expression is not a member of native snapshot: {e.op}/{e.width}')
            memo[e] = index[key]
        return memo[e]

    found = [match(o.expr) for o in program.outputs]
    if found != roots:
        raise ValueError('candidate output does not match its native output root')
    return dict(output_eclasses=found, witnessed_nodes=len(memo))


def _extract(snapshot, language, program, max_candidates, stats):
    nodes, roots = _nodes_and_roots(snapshot, language.definitions)
    pools = []
    unique = set()

    @lru_cache(maxsize=20000)
    def metrics(e):
        return _metrics((e,))[1]

    @lru_cache(maxsize=20000)
    def stable(e):
        return (e.op, e.width, e.value if e.value is not None else -1, e.name or '', tuple(stable(a) for a in e.args))

    def score(e, objective):
        m = metrics(e)
        if objective == 'depth': primary = (m['depth'], m['area'])
        elif objective == 'balanced': primary = (m['area'] + 2*m['depth'], m['depth'])
        else: primary = (m['area'], m['depth'])
        return primary + (m['nodes'], stable(e))

    def build(tag, args):
        d = language.definitions[tag]
        return Expr(d['op'], d['width'], tuple(args), d['value'], d['name'])

    def add_candidate(name, expressions):
        signature = tuple(expressions)
        if signature in unique:
            return
        candidate = Program(program.inputs, tuple(replace(o, expr=e) for o, e in zip(program.outputs, signature))).validate()
        unique.add(signature)
        pools.append(dict(name=name, program=candidate, proxy=proxy(candidate)))

    add_candidate('source', [o.expr for o in program.outputs])
    extracted = {}
    for objective in ('area', 'depth', 'balanced'):
        best = {}
        iterations = 0
        # Monotone finite-cost relaxation. Repeated classes are represented by
        # concrete acyclic terms; a zero-cost cycle cannot beat node count.
        for _ in range(min(128, len(nodes) + 1)):
            iterations += 1
            changed = False
            for root, tag, children in nodes:
                if not all(c in best for c in children):
                    continue
                expr = build(tag, [best[c] for c in children])
                if root not in best or score(expr, objective) < score(best[root], objective):
                    best[root] = expr
                    changed = True
            if not changed:
                break
        stats['extraction_iterations'][objective] = iterations
        if not all(root in best for root in roots):
            stats['truncation'].append('extraction_incomplete_' + objective)
            continue
        extracted[objective] = best
        add_candidate('egraph_' + objective, [best[root] for root in roots])

    # Other representatives of output e-classes expose tradeoffs that a single
    # class-wise optimum may hide when outputs share their internal DAGs.
    options = defaultdict(set)
    for best in extracted.values():
        for root, tag, children in nodes:
            if root in roots and all(c in best for c in children):
                options[root].add(build(tag, [best[c] for c in children]))
    if roots and all(options[root] for root in roots):
        chosen, shared = [], set()
        for root in roots:
            def incremental(expr):
                reachable, m = _metrics((expr,))
                return (sum(_local_cost(e)[0] for e in reachable-shared), m['depth'], m['nodes'], stable(expr))
            expr = min(options[root], key=incremental)
            chosen.append(expr)
            shared.update(_metrics((expr,))[0])
        add_candidate('egraph_shared', chosen)
        baseline = [extracted['area'][root] for root in roots] if 'area' in extracted else chosen
        for index, root in enumerate(roots):
            for j, expr in enumerate(sorted(options[root], key=lambda e: score(e, 'area'))[:6]):
                variant = baseline.copy()
                variant[index] = expr
                add_candidate(f'egraph_variant_{index}_{j}', variant)

    # Preserve the two extraction objectives before additional alternatives.
    priority = {'egraph_area': 0, 'egraph_depth': 1, 'egraph_shared': 2, 'egraph_balanced': 3}
    ordered = sorted(pools[1:], key=lambda c: (priority.get(c['name'], 4), c['proxy']['area'], c['proxy']['depth'], c['name']))
    stats['candidate_pool'] = len(pools)
    metrics.cache_clear()
    stable.cache_clear()
    return [pools[0]] + ordered[:max_candidates-1]


def optimize(program, *, profile='none', rounds=4, node_limit=5000, max_candidates=6):
    """Return source plus native e-class representatives and auditable snapshots."""
    program.validate()
    if (profile not in ('none', 'algebraic') or type(rounds) is not int or rounds < 0
            or type(node_limit) is not int or node_limit < 1 or type(max_candidates) is not int or max_candidates < 1):
        raise ValueError('invalid profile, round, node, or candidate budget')
    from egglog.bindings import EGraph, RunScheduleOutput

    language = _Language(program)
    stats = dict(engine='egglog-native', profile=profile, node_limit=node_limit, round_limit=rounds,
                 rounds_attempted=0, rounds_completed=0, saturated=False, truncation=[],
                 extraction_iterations={}, rules='typed_modular_contraction_v5', semantic_merges=0,
                 peephole_passes=0)
    engine = EGraph()
    declarations = language.declarations()
    rules = language.rules() if profile == 'algebraic' else []
    stats['registered_rule_count'] = len(rules)
    engine.run_program(*engine.parse_program('\n'.join(declarations + rules + language.source())))
    snapshot = _snapshot(engine)
    count = lambda s: sum(entry['op'] in language.definitions for entry in s.values())
    size = count(snapshot)
    stats.update(seed_nodes=size, accepted_native_nodes=size, peak_native_nodes=size)
    if size > node_limit:
        raise ValueError('native source expressions exceed node limit')
    if profile == 'algebraic':
        for _ in range(rounds):
            stats['rounds_attempted'] += 1
            (result,) = engine.run_program(*engine.parse_program('(run 1)'))
            if not isinstance(result, RunScheduleOutput):
                raise TypeError('missing egglog native run report')
            proposed = _snapshot(engine)
            size = count(proposed)
            stats['peak_native_nodes'] = max(stats['peak_native_nodes'], size)
            if size > node_limit:
                stats['truncation'].append('native_node_limit')
                break
            snapshot = proposed
            stats['accepted_native_nodes'] = size
            stats['rounds_completed'] += 1
            if not result.report.updated:
                stats['saturated'] = True
                break
        else:
            if rounds:
                stats['truncation'].append('round_limit')
    candidates = _extract(snapshot, language, program, max_candidates, stats)
    stats['candidates'] = len(candidates)
    stats['truncated'] = bool(stats['truncation'])
    return dict(candidates=candidates, stats=stats,
                egraph=dict(schema='word-egraph-v5', nodes=snapshot, constructors=language.definitions,
                            roots=_nodes_and_roots(snapshot, language.definitions)[1],
                            registered_rules=rules,
                            registered_rules_sha256=hashlib.sha256('\n'.join(rules).encode()).hexdigest()))
