"""Deterministic, bounded algebraic control independent of equality saturation.

Flatten complete same-width addition/product trees before greedy factoring;
choose the factor present in the most terms, then exact structural lexicographic
order. Rebuild balanced trees, iterate, and retain only the source and final
checkpoint. This is a mapping-blind baseline, not an optimal factorization.

Extension, truncation, mux and other operators are opaque to algebraic moves.
Their children may be optimized without moving an operation across the boundary.
The v5 cost proxy is reused only to report comparable operation counts.
"""
from collections import defaultdict
from dataclasses import replace
from functools import lru_cache
from time import monotonic

from word_ir_v5 import Expr, Program
from word_egraph_v5 import proxy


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


def optimize(program, *, passes=8, node_limit=5000, term_limit=1024,
             rewrite_limit=10000, max_candidates=2):
    """Return source + one final Program candidate, stats, and a bounded status.

    A pass interrupted by a budget is discarded, preserving the last completed
    checkpoint. Node limit is a completed-pass cap, not a peak allocation cap;
    callers should additionally use the worker's external wall-clock timeout.
    No returned candidate is an equivalence verdict.
    """
    for name,value,minimum in (('passes',passes,0),('node_limit',node_limit,1),
                               ('term_limit',term_limit,1),('rewrite_limit',rewrite_limit,0),
                               ('max_candidates',max_candidates,1)):
        if type(value) is not int or value < minimum:
            raise ValueError(f'{name} must be an integer of at least {minimum}')
    program.validate()
    started = monotonic()
    current = program
    source_nodes = _node_count(program)
    stats = dict(engine='deterministic-multipass-algebraic', passes_attempted=0,
                 passes_completed=0, factorings_attempted=0, factorings_committed=0,
                 peak_flattened_terms=0, source_nodes=source_nodes,
                 stop_reason='pass_limit',candidate_cap_excluded=0,
                 budgets=dict(passes=passes,node_limit=node_limit,term_limit=term_limit,
                              rewrite_limit=rewrite_limit,max_candidates=max_candidates),
                 fixed_point=False, mapping_feedback_used=False, egraph_used=False)
    if source_nodes > node_limit:
        stats['stop_reason'] = 'source_node_limit'
    else:
        for _ in range(passes):
            stats['passes_attempted'] += 1
            step = _Pass(term_limit,rewrite_limit-stats['factorings_attempted'])
            try:
                outputs = tuple(replace(o,expr=step.visit(o.expr)) for o in current.outputs)
                candidate = Program(program.inputs,outputs).validate()
                if _node_count(candidate) > node_limit:
                    raise BudgetExceeded('node_limit')
            except BudgetExceeded as exc:
                stats['stop_reason'] = str(exc)
                break
            else:
                stats['passes_completed'] += 1
                stats['factorings_committed'] += step.factorings
                if candidate == current:
                    stats.update(stop_reason='fixed_point',fixed_point=True)
                    break
                current = candidate
            finally:
                stats['factorings_attempted'] += step.factorings
                stats['peak_flattened_terms'] = max(stats['peak_flattened_terms'],step.peak_terms)
                step.key.cache_clear()
    candidates = [dict(name='source',program=program,proxy=proxy(program))]
    if current != program:
        if max_candidates >= 2:
            candidates.append(dict(name='multipass_algebraic',program=current,proxy=proxy(current)))
        else:
            stats['candidate_cap_excluded'] = 1
    stats.update(final_nodes=_node_count(current),candidates=len(candidates),seconds=monotonic()-started)
    return dict(candidates=candidates,stats=stats,requires_equivalence_validation=True)
