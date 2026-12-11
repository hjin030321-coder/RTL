"""v10 representation-only repair of frozen v8 native extraction.

The rule set, graph rounds, proxy, beam ordering, candidate cap, and native
membership checks are unchanged. A per-invocation immutable expression arena
avoids recursively hashing a shared DAG as an expanded tree. No baseline
candidate is imported. Only the last accepted native snapshot is extracted.
"""
from collections import defaultdict
from dataclasses import FrozenInstanceError, replace
from itertools import islice, product
from time import monotonic

from word_ir_v5 import Expr, Program
import word_egraph_v5 as old
import word_egraph_v8 as frozen

Language = frozen.Language
program_metrics = frozen.program_metrics
snapshot_record = frozen.snapshot_record
_arrivals = frozen._arrivals
_stable = frozen._stable
_partial_witnesses = frozen._partial_witnesses
local_rules = frozen.local_rules
gauss_rules = frozen.gauss_rules


class _CachedExpr(Expr):
    """Same immutable value and hash as Expr, with its hash computed once.

    Children in an arena are already cached and canonical. Equality remains
    structural (including comparisons to ordinary Expr), never hash-only.
    """
    def __init__(self, op, width, args=(), value=None, name=None):
        super().__init__(op, width, args, value, name)
        object.__setattr__(self, '_cached_hash', hash((op, width, args, value, name)))

    def __hash__(self):
        return self._cached_hash

    def __eq__(self, other):
        if self is other:return True
        if not isinstance(other, Expr):return NotImplemented
        return (self.op,self.width,self.args,self.value,self.name) == (other.op,other.width,other.args,other.value,other.name)

    def __setattr__(self, name, value):
        raise FrozenInstanceError("cannot assign to field " + repr(name))

    def __delattr__(self, name):
        raise FrozenInstanceError("cannot delete field " + repr(name))


class ExpressionArena:
    """Local hash-consing without changing the portable word-ir-v5 schema."""
    def __init__(self):
        self._values = {}
        # Retain originals as well as IDs so an ID cannot be reused in this arena.
        self._identities = {}

    def make(self, op, width, args=(), value=None, name=None):
        children = tuple(self.intern(a) for a in args)
        key = (op,width,children,value,name)
        found = self._values.get(key)
        if found is None:
            found = _CachedExpr(op,width,children,value,name)
            self._values[key] = found
            self._identities[id(found)] = (found,found)
        return found

    def intern(self, expression):
        known = self._identities.get(id(expression))
        if known is not None:
            assert known[0] is expression
            return known[1]
        found = self.make(expression.op,expression.width,expression.args,expression.value,expression.name)
        self._identities[id(expression)] = (expression,found)
        return found

    def program(self, program):
        return Program(program.inputs,tuple(replace(o,expr=self.intern(o.expr)) for o in program.outputs))


def _extract(snapshot,language,program,arrivals,cap,beam,stats):
    arena = ExpressionArena()
    program = arena.program(program)
    nodes,roots=old._nodes_and_roots(snapshot,language.definitions);pools=defaultdict(list)
    metrics={};shapes={}
    def metric(e):
        if e not in metrics:
            p=Program(program.inputs,(replace(program.outputs[0],expr=e),))
            metrics[e]=program_metrics(p,arrivals)
        return metrics[e]
    def shape(e):
        if e not in shapes:
            factors=set();pending=[e];seen=set()
            while pending:
                a=pending.pop()
                if a in seen:continue
                seen.add(a);pending.extend(a.args)
                if a.op=='mul':
                    for i in (0,1):
                        if a.args[i].op in ('add','sub','mux'):factors.add(_stable(a.args[1-i]))
            shapes[e]=tuple(sorted(factors))
        return shapes[e]
    def score(e,objective='area'):
        m=metric(e);lead=(m['arrival'],m['area']) if objective=='arrival' else (m['area'],m['arrival'])
        return lead+(m['nodes'],_stable(e))
    def prune(entries):
        unique={e:c for e,c in entries};chosen=[]
        def take(e):
            if e not in chosen and len(chosen)<beam:chosen.append(e)
        ordered=sorted(unique,key=score)
        if ordered:
            take(ordered[0]);take(min(ordered,key=lambda e:score(e,'arrival')))
            grouped=defaultdict(list)
            for e in ordered:grouped[(metric(e)['mul_nodes'],shape(e))].append(e)
            for key,items in sorted(grouped.items(),key=lambda item:score(item[1][0])):take(items[0])
            for e in ordered:take(e)
        return [(e,unique[e]) for e in chosen]
    work=0;budget=200000;rounds=0;stop=False
    for _ in range(24):
        rounds+=1;changed=False
        for root,tag,children in nodes:
            if not all(pools[c] for c in children):continue
            d=language.definitions[tag];new=list(pools[root])
            for choices in islice(product(*(pools[c][:4] for c in children)),64):
                work+=1
                if work>budget:stop=True;break
                used=frozenset().union(*(v[1] for v in choices))
                if root in used:continue
                e=arena.make(d['op'],d['width'],tuple(v[0] for v in choices),d['value'],d['name'])
                if metric(e)['nodes']<=256:new.append((e,used|{root}))
            chosen=prune(new)
            if [v[0] for v in chosen]!=[v[0] for v in pools[root]]:pools[root]=chosen;changed=True
            if stop:break
        if stop or not changed:break
    stats.update(extraction_iterations=rounds,extraction_work=work,extraction_work_limit=budget,
                 extraction_beam=beam,root_combination_beam=64)
    if stop:stats['truncation'].append('extraction_work_limit')
    if rounds==24 and changed:stats['truncation'].append('extraction_round_limit')
    candidates=[];seen=set()
    def add(name,p):
        p=arena.program(p)
        key=tuple(o.expr for o in p.outputs)
        if key in seen:return
        old.check_word_membership_v5(p,snapshot_record(snapshot,language))
        seen.add(key);candidates.append(dict(name=name,program=p,proxy=old.proxy(p),extraction=program_metrics(p,arrivals)))
    add('source',program)
    # A bounded beam scores the union of all output DAGs, not root-local costs.
    joint=[[]]
    for root in roots:
        if not pools[root]:joint=[];break
        combinations_=[xs+[e] for xs in joint for e,_ in pools[root]]
        def js(xs):
            p=Program(program.inputs,tuple(replace(o,expr=e) for o,e in zip(program.outputs,xs)))
            m=program_metrics(p,arrivals)
            return m['area'],m['arrival'],m['nodes'],tuple(_stable(e) for e in xs)
        joint=sorted(combinations_,key=js)[:64]
    for i,xs in enumerate(joint):
        add(f'native_joint_{i}',Program(program.inputs,tuple(replace(o,expr=e) for o,e in zip(program.outputs,xs))).validate())
    # Source-rule witnesses are not imported into the e-graph. They are emitted
    # only when the frozen native graph independently contains every expression.
    witnesses=[('partial_'+str(i),p) for i,p in enumerate(_partial_witnesses(program))]
    if language.extended:
        local,_=local_rules(program);gauss,_=gauss_rules(program)
        witnesses += [('local_rule_witness',local),('gauss_pair_witness',gauss)]
    stats['native_witnesses_checked']=len(witnesses);stats['native_witnesses_accepted']=0
    for name,p in witnesses:
        try:add(name,p);stats['native_witnesses_accepted']+=1
        except ValueError:pass
    source=candidates[0];remaining=candidates[1:];picked=[]
    def take(c):
        if c not in picked and len(picked)<cap-1:picked.append(c)
    def cs(c,objective):
        m=c['extraction'];lead=(m['arrival'],m['area']) if objective=='arrival' else (m['area'],m['arrival'])
        return lead+(m['nodes'],c['name'])
    if remaining:
        take(min(remaining,key=lambda c:cs(c,'area')))
        take(min(remaining,key=lambda c:cs(c,'arrival')))
        for c in remaining:
            if c['name']=='gauss_pair_witness':take(c)
        by_mul=defaultdict(list)
        for c in remaining:by_mul[c['proxy']['mul_nodes']].append(c)
        for _,items in sorted(by_mul.items()):take(min(items,key=lambda c:cs(c,'arrival')))
        for c in sorted(remaining,key=lambda c:cs(c,'arrival' if any(arrivals.values()) else 'area')):take(c)
    stats['candidate_pool']=len(candidates);stats['candidate_cap_excluded']=max(0,len(candidates)-cap)
    return [source]+picked


def optimize(program, *, profile='extended', arrivals=None, rounds=4,
             node_limit=5000, max_candidates=8, beam=8, progress=None):
    """Use v8 search/selection semantics with phase visibility and cached DAGs.

    progress(event, snapshot=None) receives complete accepted snapshots only.
    Native node limits still apply after each indivisible native run, as in v8.
    This routine does not promise a wall-clock bound; the worker supervisor owns
    the unchanged external budget and retains the source checkpoint on timeout.
    """
    program.validate();values=_arrivals(program,arrivals)
    if profile not in ('basic','extended') or any(type(v) is not int or v<minimum for v,minimum in
        ((rounds,0),(node_limit,1),(max_candidates,1),(beam,1))):raise ValueError('invalid optimization protocol')
    from egglog.bindings import EGraph,RunScheduleOutput
    start=monotonic();stats=dict(engine='egglog-native',implementation='word_egraph_v10',profile=profile,
        arrivals=values,node_limit=node_limit,round_limit=rounds,rounds_attempted=0,rounds_completed=0,
        saturated=False,truncation=[],semantic_merges=0,source_only=True,external_candidates_imported=0,
        extraction_proxy='typed_word_cost_with_input_arrivals_constant_shifts_free',
        extraction_strategy='final_snapshot_cached_dag',phase_seconds={})
    active={}
    def event(phase,boundary,*,snapshot=None,**details):
        now=monotonic();key=(phase,details.get('round'))
        if boundary=='begin':active[key]=now
        elif key in active:
            duration=now-active.pop(key)
            details['duration']=duration
            stats['phase_seconds'][phase]=stats['phase_seconds'].get(phase,0)+duration
        if progress is not None:
            progress(dict(phase=phase,boundary=boundary,optimizer_seconds=now-start,
                          stats=dict(stats),**details),snapshot=snapshot)

    event('initialize','begin')
    # The source is normalized only inside extraction; native graph generation
    # retains the exact frozen v8 source and constructor order.
    language=Language(program,profile=='extended');engine=EGraph();rules=language.rules()
    stats['registered_rule_count']=len(rules)
    engine.run_program(*engine.parse_program('\n'.join(language.declarations()+rules+language.source())))
    event('initialize','end')
    count=lambda s:sum(n['op'] in language.definitions for n in s.values())
    event('snapshot','begin',round=0)
    snapshot=old._snapshot(engine);size=count(snapshot)
    stats.update(seed_nodes=size,accepted_native_nodes=size,peak_native_nodes=size)
    if size>node_limit:raise ValueError('source graph exceeds native node limit')
    event('snapshot','end',round=0,serialized_nodes=len(snapshot),accepted_native_nodes=size,
          snapshot=snapshot_record(snapshot,language))
    for index in range(1,rounds+1):
        stats['rounds_attempted']+=1
        event('saturation','begin',round=index)
        (result,)=engine.run_program(*engine.parse_program('(run 1)'))
        if not isinstance(result,RunScheduleOutput):raise ValueError('native run result is missing')
        event('saturation','end',round=index)
        event('snapshot','begin',round=index)
        proposed=old._snapshot(engine);size=count(proposed)
        stats['peak_native_nodes']=max(size,stats['peak_native_nodes'])
        if size>node_limit:
            stats['truncation'].append('native_node_limit')
            event('snapshot','end',round=index,serialized_nodes=len(proposed),accepted=False,
                  accepted_native_nodes=stats['accepted_native_nodes'],proposed_native_nodes=size)
            break
        snapshot=proposed;stats['accepted_native_nodes']=size;stats['rounds_completed']+=1
        event('snapshot','end',round=index,serialized_nodes=len(snapshot),accepted=True,
              accepted_native_nodes=size,snapshot=snapshot_record(snapshot,language))
        if not result.report.updated:stats['saturated']=True;break
    else:
        if rounds:stats['truncation'].append('round_limit')
    event('extract','begin')
    try:
        candidates=_extract(snapshot,language,program,values,max_candidates,beam,stats)
    finally:
        # Avoid retaining expressions from this invocation in the frozen helper.
        _stable.cache_clear()
    stats.update(candidates=len(candidates),truncated=bool(stats['truncation']))
    event('extract','end',candidates=len(candidates))
    stats['seconds']=monotonic()-start
    return dict(candidates=candidates,stats=stats,egraph=snapshot_record(snapshot,language))

