"""Round 9 deterministic source-level checkpoint and arrival baseline.

The algebraic pass is a source-level port of the frozen v7 _Pass; local MUX,
constant, and Gauss identities are ports of the frozen v8 deterministic rules.
These ports intentionally import neither egraph code nor mapping tools.

Candidate order is fixed: source; four rules prefixes; source reassociation;
isolated MUX arms; each prefix reassociated. Structural duplicates are aliases.
Every generated candidate is recorded before first-N capping, without mapped
feedback or benchmark identifiers. This is a bounded heuristic, not an optimal
factorizer, reassociator, CSE solver, or strongest possible compiler baseline.

All identities act inside equal-width modular rings. Extension, slice, concat,
MUX and other boundaries remain intact. Independent equivalence validation is
required for every returned candidate. Proxies are not mapped area or timing.
"""
from collections import Counter, defaultdict
from dataclasses import replace
from functools import lru_cache
import hashlib
import heapq
from itertools import product
import json
from math import ceil, log2
from time import monotonic

from word_ir_v5 import Expr, Program

PASSES = 8
TERM_LIMIT = 1024
REWRITE_LIMIT = 10000
REASSOCIATION_WORK_LIMIT = 200000
GAUSS_MATCH_LIMIT = 200000
MUX_ARM_LIMIT = 8


def _nodes(program):
    seen, pending = set(), [o.expr for o in program.outputs]
    while pending:
        e = pending.pop()
        if e not in seen:
            seen.add(e)
            pending.extend(e.args)
    return seen


def _stable(e):
    return (e.op, e.width, e.value if e.value is not None else -1,
            e.name or '', tuple(_stable(a) for a in e.args))


def _bin(op, width, a, b):
    return Expr(op, width, (a, b))


def _arrivals(program, arrivals):
    names = {p.name for p in program.inputs}
    values = {} if arrivals is None else dict(arrivals)
    if set(values) - names or any(type(v) is not int or v < 0 for v in values.values()):
        raise ValueError('arrivals require known inputs and nonnegative integer proxy times')
    return {name: values.get(name, 0) for name in sorted(names)}


def _cost(e, constant_shifts_free=False):
    # Identical to frozen v5 reporting cost, with the v8 timing variant opt-in.
    if e.op in ('input', 'const', 'slice', 'zext', 'sext', 'concat'):
        return 0, 0
    if e.op == 'mul':
        return e.width * e.width, max(1, 2 * ceil(log2(e.width + 1)))
    if e.op in ('add', 'sub'):
        return e.width, max(1, ceil(log2(e.width + 1)))
    if e.op in ('shl', 'lshr', 'ashr'):
        if constant_shifts_free and e.args[1].op == 'const':
            return 0, 0
        return e.width * max(1, ceil(log2(e.width))), max(1, ceil(log2(e.width)))
    return e.width, 1


def _metrics(program, values, constant_shifts_free):
    memo = {}
    def visit(e):
        if e not in memo:
            memo[e] = (values.get(e.name, 0) if e.op == 'input' else
                       max((visit(a) for a in e.args), default=0) +
                       _cost(e, constant_shifts_free)[1])
        return memo[e]
    delay = max((visit(o.expr) for o in program.outputs), default=0)
    operations = [e for e in memo if e.op not in ('input', 'const')]
    return dict(area=sum(_cost(e, constant_shifts_free)[0] for e in memo),
                depth=delay, nodes=len(memo), op_nodes=len(operations),
                mul_nodes=sum(e.op == 'mul' for e in memo),
                op_counts=dict(sorted(Counter(e.op for e in operations).items())))


def proxy(program):
    program.validate()
    return _metrics(program, {}, False)


def program_metrics(program, arrivals=None):
    program.validate()
    m = _metrics(program, _arrivals(program, arrivals), True)
    return dict(area=m['area'], arrival=m['depth'], nodes=m['nodes'], mul_nodes=m['mul_nodes'])


class BudgetExceeded(Exception):
    pass


def _node_count(program):
    seen, pending = set(), [o.expr for o in program.outputs]
    while pending:
        e = pending.pop()
        if e not in seen:
            seen.add(e)
            pending.extend(e.args)
    return len(seen)


class _Pass:
    def __init__(self, term_limit, rewrite_limit):
        self.term_limit, self.rewrite_limit = term_limit, rewrite_limit
        self.factorings = 0
        self.peak_terms = 0
        self.memo = {}

    @lru_cache(maxsize=None)
    def key(self, e):
        return (e.op, e.width, e.name or '', -1 if e.value is None else e.value,
                tuple(self.key(a) for a in e.args))

    def flatten(self, op, width, expressions):
        pending, leaves = list(reversed(expressions)), []
        while pending:
            e = pending.pop()
            if e.op == op and e.width == width:
                pending.extend(reversed(e.args))
            else:
                leaves.append(e)
                self.peak_terms = max(self.peak_terms, len(leaves))
                if len(leaves) > self.term_limit:
                    raise BudgetExceeded('term_limit')
        return leaves

    @staticmethod
    def balanced(op, width, terms):
        if len(terms) == 1:
            return terms[0]
        middle = len(terms)//2
        return Expr(op, width, (_Pass.balanced(op,width,terms[:middle]),
                               _Pass.balanced(op,width,terms[middle:])))

    def sum_terms(self, width, terms):
        terms = self.flatten('add', width, terms)
        constant = sum(e.value for e in terms if e.op == 'const') % (1 << width)
        terms = [e for e in terms if e.op != 'const']
        if constant or not terms:
            terms.append(Expr('const', width, value=constant))
        return sorted(terms, key=self.key)

    def sum(self, width, terms):
        return self.balanced('add', width, self.sum_terms(width, terms))

    def product(self, width, terms):
        terms = self.flatten('mul', width, terms)
        constant, rest = 1, []
        for e in terms:
            if e.op == 'const':
                constant = (constant * e.value) % (1 << width)
            else:
                rest.append(e)
        if constant == 0:
            return Expr('const', width, value=0)
        if constant != 1 or not rest:
            rest.append(Expr('const', width, value=constant))
        return self.balanced('mul', width, sorted(rest,key=self.key))

    def factor_step(self):
        if self.factorings >= self.rewrite_limit:
            raise BudgetExceeded('rewrite_limit')
        self.factorings += 1

    def factor_sum(self, width, terms):
        terms = self.sum_terms(width, terms)
        while True:
            occurrences = defaultdict(list)
            products = {}
            for i, term in enumerate(terms):
                if term.op == 'mul' and term.width == width:
                    products[i] = self.flatten('mul',width,[term])
                    for factor in set(products[i]):
                        # 0/1 are folded by product(); no expansion of bare terms.
                        occurrences[factor].append(i)
            choices = [factor for factor,indices in occurrences.items() if len(indices) >= 2]
            if not choices:
                return self.balanced('add',width,terms)
            factor = min(choices,key=lambda e:(-len(occurrences[e]),self.key(e)))
            self.factor_step()
            selected, residuals = set(occurrences[factor]), []
            for i in occurrences[factor]:
                factors = list(products[i])
                factors.remove(factor)  # Remove one occurrence, including squares.
                residuals.append(self.product(width,factors))
            contracted = self.product(width,[factor,self.sum(width,residuals)])
            terms = self.sum_terms(width,[t for i,t in enumerate(terms) if i not in selected]+[contracted])

    def subtract(self, width, left, right):
        if left == right:
            return Expr('const',width,value=0)
        if right.op == 'const' and right.value == 0:
            return left
        if left.op == right.op == 'const':
            return Expr('const',width,value=(left.value-right.value)%(1 << width))
        if left.op == right.op == 'mul':
            lf, rf = self.flatten('mul',width,[left]), self.flatten('mul',width,[right])
            common = set(lf) & set(rf)
            if common:
                factor = min(common,key=self.key)
                self.factor_step()
                lf.remove(factor);rf.remove(factor)
                rest = Expr('sub',width,(self.product(width,lf),self.product(width,rf)))
                return self.product(width,[factor,rest])
        return Expr('sub',width,(left,right))

    def visit(self, e):
        if e in self.memo:
            return self.memo[e]
        if e.op in ('add','mul'):
            # Flatten before recursively visiting leaves. Factoring a left add
            # subtree first could consume a globally more frequent factor.
            leaves = self.flatten(e.op,e.width,[e])
            leaves = [self.visit(a) for a in leaves]
            result = (self.factor_sum(e.width,leaves) if e.op == 'add'
                      else self.product(e.width,leaves))
        else:
            args = tuple(self.visit(a) for a in e.args)
            result = (self.subtract(e.width,*args) if e.op == 'sub'
                      else replace(e,args=args))
        self.memo[e] = result
        return result



def constant_form(x,value):
    """A fixed exact same-width shift/add/sub form for small source constants."""
    w=x.width
    if not 2<=value<=31:return None
    shift=lambda k:x if k==0 else Expr('shl',w,(x,Expr('const',w,value=k)))
    if value&(value-1)==0:return shift(value.bit_length()-1)
    if (value+1)&value==0:return _bin('sub',w,shift((value+1).bit_length()-1),x)
    if value.bit_count()>3:return None
    terms=[shift(k) for k in reversed(range(value.bit_length())) if value>>k&1]
    result=terms[0]
    for term in terms[1:]:result=_bin('add',w,result,term)
    return result


def _rewrite(program,replacements):
    memo={}
    def visit(e):
        if e not in memo:
            memo[e]=replacements[e] if e in replacements else replace(e,args=tuple(visit(a) for a in e.args))
        return memo[e]
    return Program(program.inputs,tuple(replace(o,expr=visit(o.expr)) for o in program.outputs)).validate()


def local_rules(program):
    """Fixed postorder application of the same MUX and constant identities."""
    memo={};applied=defaultdict(int)
    def visit(e):
        if e in memo:return memo[e]
        result=replace(e,args=tuple(visit(a) for a in e.args))
        if result.op=='mux':
            s,a,b=result.args
            if a.op==b.op and a.op in ('add','mul'):
                for i,j in product(range(2),repeat=2):
                    if a.args[i]==b.args[j]:
                        inner=Expr('mux',e.width,(s,a.args[1-i],b.args[1-j]))
                        result=_bin(a.op,e.width,inner,a.args[i]);applied['mux_'+a.op]+=1;break
        if result.op=='mul':
            for i in (0,1):
                c=result.args[i]
                form=constant_form(result.args[1-i],c.value) if c.op=='const' else None
                if form is not None:result=form;applied['constant_shift']+=1;break
        memo[e]=result;return result
    result=Program(program.inputs,tuple(replace(o,expr=visit(o.expr)) for o in program.outputs)).validate()
    return result,dict(applied)


def gauss_rules(program, *, work=None):
    """Match observable same-width real/imag subterms, preserving all boundaries."""
    work = {} if work is None else work
    work['matches_examined'] = 0
    nodes=sorted(_nodes(program),key=_stable);replacements={};pairs=0
    def mul(e,a,b,w):return e.op=='mul' and e.width==w and (e.args==(a,b) or e.args==(b,a))
    for real in nodes:
        if real in replacements or real.op!='sub' or any(a.op!='mul' for a in real.args):continue
        w=real.width;found=False
        for li,ri in product((0,1),repeat=2):
            ar,wr=real.args[0].args[li],real.args[0].args[1-li]
            ai,wi=real.args[1].args[ri],real.args[1].args[1-ri]
            for imag in nodes:
                if work['matches_examined'] >= GAUSS_MATCH_LIMIT:
                    raise BudgetExceeded('gauss_match_limit')
                work['matches_examined'] += 1
                if imag in replacements or imag.op!='add' or imag.width!=w:continue
                for j in (0,1):
                    if mul(imag.args[j],ar,wi,w) and mul(imag.args[1-j],ai,wr,w):
                        k1=_bin('mul',w,wr,_bin('add',w,ar,ai))
                        k2=_bin('mul',w,ar,_bin('sub',w,wi,wr))
                        k3=_bin('mul',w,ai,_bin('add',w,wr,wi))
                        replacements[real]=_bin('sub',w,k1,k3)
                        replacements[imag]=_bin('add',w,k1,k2)
                        pairs+=1;found=True;break
                if found:break
            if found:break
    return _rewrite(program,replacements),pairs


def _multipass(program, node_limit):
    """Frozen v7 pass decisions; preserve the last complete pass on a budget."""
    current = program
    stats = dict(passes_attempted=0, passes_completed=0, factorings_attempted=0,
                 factorings_committed=0, peak_flattened_terms=0, work=0,
                 stop_reason='pass_limit', fixed_point=False)
    for _ in range(PASSES):
        stats['passes_attempted'] += 1
        step = _Pass(TERM_LIMIT, REWRITE_LIMIT - stats['factorings_attempted'])
        try:
            proposed = Program(program.inputs, tuple(replace(o, expr=step.visit(o.expr))
                               for o in current.outputs)).validate()
            if _node_count(proposed) > node_limit:
                raise BudgetExceeded('node_limit')
        except BudgetExceeded as exc:
            stats['stop_reason'] = str(exc)
            break
        else:
            stats['passes_completed'] += 1
            stats['factorings_committed'] += step.factorings
            if proposed == current:
                stats.update(stop_reason='fixed_point', fixed_point=True)
                break
            current = proposed
        finally:
            stats['factorings_attempted'] += step.factorings
            stats['peak_flattened_terms'] = max(stats['peak_flattened_terms'], step.peak_terms)
            stats['work'] += len(step.memo) + step.factorings
            step.key.cache_clear()
    return current, stats


class _Reassociate:
    """Earliest-ready pairing with existing shared sums treated as atoms.

    Reusable sums are roots of maximal addition regions, output roots, or
    nodes with multiple uses. Their exact leaf multisets must fit strictly
    inside a larger same-width region. Multiplicity matters: x+x is two terms.
    Shared subgraphs are never flattened at a consumer. Smaller signatures
    prevent cycles. This is structural CSE, without polynomial matching.
    """
    def __init__(self, program, arrivals):
        self.arrivals = arrivals
        self.memo, self.ready_memo, self.flat_memo = {}, {}, {}
        self.work = self.reused_sums = self.merges = self.peak_terms = 0
        nodes = _nodes(program)
        uses = Counter(o.expr for o in program.outputs)
        region_roots = {o.expr for o in program.outputs}
        for e in nodes:
            for child in e.args:
                uses[child] += 1
                if e.op != 'add' or e.width != child.width:
                    region_roots.add(child)
        self.protected = {e for e in nodes if uses[e] > 1 and e.op == 'add'}
        eligible = (region_roots | self.protected) & nodes
        self.templates = []
        for e in sorted(eligible, key=_stable):
            if e.op == 'add':
                terms = self.flatten(e)
                self.templates.append((e, Counter(terms), len(terms)))
        self.templates.sort(key=lambda entry: (-entry[2], _stable(entry[0])))

    def tick(self):
        if self.work >= REASSOCIATION_WORK_LIMIT:
            raise BudgetExceeded('reassociation_work_limit')
        self.work += 1

    def flatten(self, root):
        if root in self.flat_memo:
            return self.flat_memo[root]
        pending, terms = list(reversed(root.args)), []
        while pending:
            self.tick()
            e = pending.pop()
            if e.op == 'add' and e.width == root.width and e not in self.protected:
                pending.extend(reversed(e.args))
            else:
                terms.append(e)
                self.peak_terms = max(self.peak_terms, len(terms))
                if len(terms) > TERM_LIMIT:
                    raise BudgetExceeded('term_limit')
        self.flat_memo[root] = terms
        return terms

    def ready(self, e):
        if e not in self.ready_memo:
            self.tick()
            self.ready_memo[e] = (self.arrivals[e.name] if e.op == 'input' else
                max((self.ready(a) for a in e.args), default=0) + _cost(e, True)[1])
        return self.ready_memo[e]

    def combine(self, width, atoms):
        heap, serial = [], 0
        for atom in atoms:
            heapq.heappush(heap, (self.ready(atom), _stable(atom), serial, atom))
            serial += 1
        while len(heap) > 1:
            self.tick()
            a, b = heapq.heappop(heap)[3], heapq.heappop(heap)[3]
            merged = _bin('add', width, a, b)
            heapq.heappush(heap, (self.ready(merged), _stable(merged), serial, merged))
            serial += 1
            self.merges += 1
        return heap[0][3]

    def visit(self, e):
        if e in self.memo:
            return self.memo[e]
        self.tick()
        if e.op != 'add':
            result = replace(e, args=tuple(self.visit(a) for a in e.args))
        else:
            terms = self.flatten(e)
            remaining, atoms = Counter(terms), []
            for template, counts, length in self.templates:
                self.tick()
                if template.width != e.width or length >= len(terms):
                    continue
                while all(remaining[t] >= count for t, count in counts.items()):
                    self.tick()
                    atoms.append(self.visit(template))
                    remaining.subtract(counts)
                    self.reused_sums += 1
            for term in sorted(remaining, key=_stable):
                if remaining[term] > 0:
                    atoms.extend([self.visit(term)] * remaining[term])
            result = self.combine(e.width, atoms)
        self.memo[e] = result
        return result


def _reassociate(program, arrivals, info):
    # Allocate before __init__ so even an interrupted template scan is counted.
    step = _Reassociate.__new__(_Reassociate)
    try:
        step.__init__(program, arrivals)
        return Program(program.inputs, tuple(replace(o, expr=step.visit(o.expr))
                       for o in program.outputs)).validate()
    finally:
        info.update(work=step.work, reused_sums=step.reused_sums,
                    addition_merges=step.merges, peak_terms=step.peak_terms,
                    protected_sums=len(step.protected), templates=len(step.templates))


def _identity(program):
    return hashlib.sha256(json.dumps(program.to_dict(), sort_keys=True,
                         separators=(',', ':')).encode()).hexdigest()


def optimize(program, *, arrivals=None, node_limit=5000, max_candidates=8):
    """Return a deterministic first-N pool, complete generation/cap accounting.

    Source survives every budget. Node limits apply at complete checkpoints,
    not peak allocation; flattening, factor rewrites, Gauss matching and arrival
    work also have fixed bounds. A worker timeout remains a separate safeguard.
    The candidate cap does not stop generation or change the uncapped pool.
    """
    for name, value in (('node_limit', node_limit), ('max_candidates', max_candidates)):
        if type(value) is not int or value < 1:
            raise ValueError(f'{name} must be a positive integer')
    program.validate()
    values = _arrivals(program, arrivals)
    started = monotonic()
    pool, seen, stages, truncation = [], {}, [], []
    stats = dict(engine='deterministic-checkpoint-arrival-v9', source_only=True,
                 egraph_used=False, mapping_feedback_used=False,
                 external_candidates_imported=0, arrivals=values,
                 source_nodes=_node_count(program), stages=stages, work=0,
                 stop_reason='completed', truncation=truncation,
                 ordering=['source', 'multipass', 'local_rules', 'gauss_rules',
                           'final_multipass', 'source_arrival', 'mux_arm_structural',
                           'prefix_arrival'],
                 budgets=dict(node_limit=node_limit, max_candidates=max_candidates,
                     multipass_passes=PASSES, term_limit=TERM_LIMIT,
                     factor_rewrites_per_multipass=REWRITE_LIMIT,
                     gauss_match_limit=GAUSS_MATCH_LIMIT,
                     reassociation_work_limit=REASSOCIATION_WORK_LIMIT,
                     mux_arm_limit=MUX_ARM_LIMIT),
                 extraction_proxy='typed_word_cost_with_input_arrivals_constant_shifts_free')

    def record(name, candidate, info=None):
        info = {} if info is None else info
        candidate.validate()
        count = _node_count(candidate)
        row = dict(name=name, nodes=count, details=info)
        stages.append(row)
        if name != 'source' and count > node_limit:
            row['status'] = 'node_limit'
            truncation.append(name + ':node_limit')
            return False
        if candidate in seen:
            old = seen[candidate]
            old['aliases'].append(name)
            row.update(status='duplicate', candidate_name=old['name'])
        else:
            item = dict(name=name, program=candidate, proxy=proxy(candidate), aliases=[],
                        extraction=program_metrics(candidate, values))
            seen[candidate] = item
            pool.append(item)
            row.update(status='retained', candidate_name=name)
        return True

    def attempt(name, base, operation):
        info = {}
        try:
            candidate = operation(info)
        except BudgetExceeded as exc:
            stages.append(dict(name=name, status=str(exc), details=info))
            truncation.append(name + ':' + str(exc))
            return base
        finally:
            stats['work'] += info.get('work', 0) + info.get('matches_examined', 0)
        return candidate if record(name, candidate, info) else base

    def multi(base, info):
        candidate, details = _multipass(base, node_limit)
        info.update(details)
        if details['stop_reason'] not in ('fixed_point', 'pass_limit'):
            truncation.append('multipass:' + details['stop_reason'])
        return candidate

    record('source', program)
    if stats['source_nodes'] > node_limit:
        stats['stop_reason'] = 'source_node_limit'
        truncation.append('source_node_limit')
    else:
        current = attempt('multipass', program, lambda info: multi(program, info))
        prefixes = [('multipass', current)]

        def local(info):
            candidate, applied = local_rules(current)
            info.update(applied=applied, work=_node_count(current))
            return candidate

        current = attempt('local_rules', current, local)
        prefixes.append(('local_rules', current))

        def gauss(info):
            candidate, pairs = gauss_rules(current, work=info)
            info['pairs'] = pairs
            return candidate

        current = attempt('gauss_rules', current, gauss)
        prefixes.append(('gauss_rules', current))
        current = attempt('final_multipass', current, lambda info: multi(current, info))
        prefixes.append(('final_multipass', current))

        attempt('source_arrival', program, lambda info: _reassociate(program, values, info))

        muxes = sorted((e for e in _nodes(program) if e.op == 'mux'), key=_stable)
        arms = [(e, arm) for e in muxes for arm in (1, 2)]
        stats.update(mux_arms_available=len(arms), mux_arms_attempted=min(len(arms), MUX_ARM_LIMIT),
                     mux_arm_cap_excluded=max(0, len(arms) - MUX_ARM_LIMIT))
        if len(arms) > MUX_ARM_LIMIT:
            truncation.append('mux_arm_limit')
        for index, (mux, arm) in enumerate(arms[:MUX_ARM_LIMIT]):
            def partial(info):
                branch = Program(program.inputs, (replace(program.outputs[0], expr=mux.args[arm]),))
                transformed = multi(branch, info).outputs[0].expr
                args = list(mux.args)
                args[arm] = transformed
                return _rewrite(program, {mux: replace(mux, args=tuple(args))})
            attempt(f'mux_arm_{index:03d}', program, partial)

        for name, prefix in prefixes:
            attempt(name + '_arrival', prefix,
                    lambda info, base=prefix: _reassociate(base, values, info))

    selected = pool[:max_candidates]
    stats.update(candidate_pool=len(pool), candidates=len(selected),
                 candidate_cap_excluded=max(0, len(pool) - max_candidates),
                 excluded_candidate_names=[c['name'] for c in pool[max_candidates:]],
                 uncapped_candidates=[dict(name=c['name'], aliases=c['aliases'],
                     program_sha256=_identity(c['program']), proxy=c['proxy'],
                     extraction=c['extraction']) for c in pool],
                 truncated=bool(truncation), seconds=monotonic() - started)
    return dict(candidates=selected, stats=stats, requires_equivalence_validation=True)

