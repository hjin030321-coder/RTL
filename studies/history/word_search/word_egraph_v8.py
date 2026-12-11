"""Bounded source-only native e-graph rules and whole-program extraction.

All identities stay in one explicitly sized ring. Extraction proxies are not
mapped timing; final decisions require real mapping and independent proof.
"""
from collections import defaultdict
from dataclasses import replace
from functools import lru_cache
from itertools import islice,product,combinations
import hashlib
import json
from time import monotonic

from word_ir_v5 import Expr,Program
import word_egraph_v5 as old


def _nodes(program):
    seen=set();pending=[o.expr for o in program.outputs]
    while pending:
        e=pending.pop()
        if e not in seen:seen.add(e);pending.extend(e.args)
    return seen


@lru_cache(maxsize=30000)
def _stable(e):
    return (e.op,e.width,e.value if e.value is not None else -1,e.name or '',tuple(_stable(a) for a in e.args))


def _bin(op,w,a,b):return Expr(op,w,(a,b))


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


def gauss_rules(program):
    """Match observable same-width real/imag subterms, preserving all boundaries."""
    nodes=sorted(_nodes(program),key=_stable);replacements={};pairs=0
    def mul(e,a,b,w):return e.op=='mul' and e.width==w and (e.args==(a,b) or e.args==(b,a))
    for real in nodes:
        if real in replacements or real.op!='sub' or any(a.op!='mul' for a in real.args):continue
        w=real.width;found=False
        for li,ri in product((0,1),repeat=2):
            ar,wr=real.args[0].args[li],real.args[0].args[1-li]
            ai,wi=real.args[1].args[ri],real.args[1].args[1-ri]
            for imag in nodes:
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


def deterministic_rules(program, *, node_limit=5000):
    """Same-rule control: multipass, local rules, Gauss, then multipass once more."""
    from multipass_algebraic_v7 import optimize as multipass
    program.validate();start=monotonic()
    first=multipass(program,node_limit=node_limit)
    current=first['candidates'][-1]['program']
    current,local=local_rules(current);current,gauss=gauss_rules(current)
    second=multipass(current,node_limit=node_limit)
    transformed=second['candidates'][-1]['program']
    capped=len(_nodes(transformed))>node_limit
    if capped:transformed=program
    candidates=[dict(name='source',program=program,proxy=old.proxy(program))]
    if transformed!=program:candidates.append(dict(name='deterministic_extended',program=transformed,proxy=old.proxy(transformed)))
    return dict(candidates=candidates,stats=dict(engine='deterministic-same-rules-v8',
        ordering=['multipass','mux_constant_postorder','gauss_pairs','multipass'],local_rules=local,
        gauss_pairs=gauss,node_limit=node_limit,node_limit_fallback=capped,
        multipass_before=first['stats'],multipass_after=second['stats'],seconds=monotonic()-start))


class Language(old._Language):
    def __init__(self,program,extended):
        super().__init__(program);self.extended=extended;self.extra=[]
        if not extended:return
        mux_widths=sorted({e.width for e in self.seeds if e.op=='mux'})
        for w in mux_widths:
            mux=self.constructor('mux',w,(1,w,w))
            for op in ('add','mul'):
                tag=self.constructor(op,w,(w,w))
                for ac,bc in product(('a c','c a'),('b c','c b')):
                    self.extra.append(f'(rewrite ({mux} s ({tag} {ac}) ({tag} {bc})) ({tag} ({mux} s a b) c))')
        constants=sorted({(e.width,e.value) for e in self.seeds if e.op=='const'})
        for w,value in constants:
            x=Expr('input',w,name='a');form=constant_form(x,value)
            if form is None:continue
            def term(e):
                if e.op=='input':return 'a'
                args=[term(a) for a in e.args]
                tag=self.constructor(e.op,e.width,tuple(a.width for a in e.args),e.value,e.name)
                return '('+tag+''.join(' '+a for a in args)+')'
            rhs=term(form);const=self.constructor('const',w,(),value=value);mul=self.constructor('mul',w,(w,w))
            for lhs in (f'({mul} a ({const}))',f'({mul} ({const}) a)'):
                self.extra.append(f'(rewrite {lhs} {rhs})')
        for w in sorted(self.widths):
            add,sub,mul=(self.constructor(op,w,(w,w)) for op in ('add','sub','mul'))
            k1=f'({mul} wr ({add} ar ai))';k2=f'({mul} ar ({sub} wi wr))';k3=f'({mul} ai ({add} wr wi))'
            self.extra.append(f'(rule ((= real ({sub} ({mul} ar wr) ({mul} ai wi))) '
                f'(= imag ({add} ({mul} ar wi) ({mul} ai wr)))) '
                f'((union real ({sub} {k1} {k3})) (union imag ({add} {k1} {k2}))))')

    def rules(self):return super().rules()+self.extra


def _arrivals(program,arrivals):
    names={p.name for p in program.inputs};values={} if arrivals is None else dict(arrivals)
    if set(values)-names or any(type(v) is not int or v<0 for v in values.values()):
        raise ValueError('arrivals require known input names and nonnegative integer proxy times')
    return {n:values.get(n,0) for n in sorted(names)}


def _cost(e):
    if e.op in ('shl','lshr','ashr') and e.args[1].op=='const':return 0,0
    return old._local_cost(e)


def program_metrics(program,arrivals=None):
    values=_arrivals(program,arrivals);memo={};nodes=set()
    def visit(e):
        if e not in memo:
            nodes.add(e)
            memo[e]=(values[e.name] if e.op=='input' else max((visit(a) for a in e.args),default=0)+_cost(e)[1])
        return memo[e]
    delay=max(visit(o.expr) for o in program.outputs)
    return dict(area=sum(_cost(e)[0] for e in nodes),arrival=delay,nodes=len(nodes),
                mul_nodes=sum(e.op=='mul' for e in nodes))


def _partial_witnesses(program,limit=32):
    result=[]
    for e in sorted(_nodes(program),key=_stable):
        if e.op!='add':continue
        leaves=[];pending=[e]
        while pending:
            n=pending.pop()
            if n.op=='add' and n.width==e.width:pending.extend(reversed(n.args))
            else:leaves.append(n)
        if not 3<=len(leaves)<=8:continue
        for i,j in combinations(range(len(leaves)),2):
            a,b=leaves[i],leaves[j]
            if a.op!=b.op or a.op!='mul':continue
            for u,v in product((0,1),repeat=2):
                if a.args[u]!=b.args[v]:continue
                pair=_bin('mul',e.width,_bin('add',e.width,a.args[1-u],b.args[1-v]),a.args[u])
                terms=[pair]+[x for k,x in enumerate(leaves) if k not in (i,j)]
                expression=terms[0]
                for term in terms[1:]:expression=_bin('add',e.width,expression,term)
                candidate=_rewrite(program,{e:expression})
                if candidate not in result:result.append(candidate)
                if len(result)>=limit:return result
    return result


def _extract(snapshot,language,program,arrivals,cap,beam,stats):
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
                e=Expr(d['op'],d['width'],tuple(v[0] for v in choices),d['value'],d['name'])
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


def snapshot_record(snapshot,language):
    rules=language.rules()
    return dict(schema='word-egraph-v5',nodes=snapshot,constructors=language.definitions,
                roots=old._nodes_and_roots(snapshot,language.definitions)[1],registered_rules=rules,
                registered_rules_sha256=hashlib.sha256('\n'.join(rules).encode()).hexdigest())


def optimize(program, *, profile='extended',arrivals=None,rounds=4,node_limit=5000,max_candidates=8,beam=8):
    program.validate();values=_arrivals(program,arrivals)
    if profile not in ('basic','extended') or any(type(v) is not int or v<minimum for v,minimum in
        ((rounds,0),(node_limit,1),(max_candidates,1),(beam,1))):raise ValueError('invalid optimization protocol')
    from egglog.bindings import EGraph,RunScheduleOutput
    start=monotonic();language=Language(program,profile=='extended')
    stats=dict(engine='egglog-native',profile=profile,arrivals=values,node_limit=node_limit,round_limit=rounds,
               rounds_attempted=0,rounds_completed=0,saturated=False,truncation=[],semantic_merges=0,
               extraction_proxy='typed_word_cost_with_input_arrivals_constant_shifts_free',
               source_only=True,external_candidates_imported=0)
    engine=EGraph();rules=language.rules()
    stats['registered_rule_count']=len(rules)
    engine.run_program(*engine.parse_program('\n'.join(language.declarations()+rules+language.source())))
    snapshot=old._snapshot(engine);count=lambda s:sum(n['op'] in language.definitions for n in s.values())
    size=count(snapshot);stats.update(seed_nodes=size,accepted_native_nodes=size,peak_native_nodes=size)
    if size>node_limit:raise ValueError('source graph exceeds native node limit')
    for _ in range(rounds):
        stats['rounds_attempted']+=1
        (result,)=engine.run_program(*engine.parse_program('(run 1)'))
        if not isinstance(result,RunScheduleOutput):raise ValueError('native run result is missing')
        proposed=old._snapshot(engine);size=count(proposed);stats['peak_native_nodes']=max(size,stats['peak_native_nodes'])
        if size>node_limit:stats['truncation'].append('native_node_limit');break
        snapshot=proposed;stats['accepted_native_nodes']=size;stats['rounds_completed']+=1
        if not result.report.updated:stats['saturated']=True;break
    else:
        if rounds:stats['truncation'].append('round_limit')
    candidates=_extract(snapshot,language,program,values,max_candidates,beam,stats)
    stats.update(candidates=len(candidates),truncated=bool(stats['truncation']),seconds=monotonic()-start)
    _stable.cache_clear()
    return dict(candidates=candidates,stats=stats,egraph=snapshot_record(snapshot,language))
