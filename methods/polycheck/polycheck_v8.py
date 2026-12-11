#!/usr/bin/env python3
"""Typed polynomial checking plus exact, bounded partition of MUX selectors.

The frozen v6 parser/type elaborator is reused, independently of optimizer IR.
Every primary input bit that occurs in a MUX condition is enumerated, and the
actual condition is evaluated under each assignment. This over-approximates
support conservatively: a 16-bit bus sliced to one selector bit may exceed the
default budget rather than silently dropping its other bits. No random truth
samples, wire-name aliases, unconstrained boundary variables or assumed branch
equalities contribute proof. Left shifts by constants are ring multiplication
modulo 2**width. Truncation, extension and remaining operations stay typed.

Yosys lowering is outside this checker. The parser and normalization code are
trusted implementation components, not machine-proved verification kernels.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
from itertools import product
import json
from pathlib import Path
import tempfile
import time

import polycheck_v6 as base

Unsupported=base.Unsupported
BudgetExceeded=base.BudgetExceeded


@dataclass(frozen=True)
class Limits(base.Limits):
    selector_bit_limit: int = 6
    branch_limit: int = 64


class Work:
    """Global counters shared by selector collection, all branches and forms."""
    def __init__(self,limits):
        self.limits=limits
        self.operations=0
        self.nodes=0

    def add(self,operations=0,nodes=0):
        self.operations+=operations;self.nodes+=nodes
        if self.operations>self.limits.operation_limit:
            raise BudgetExceeded('global operation_limit exceeded')
        if self.nodes>self.limits.node_limit:
            raise BudgetExceeded('global node_limit exceeded')


def input_key(node):
    if node.op!='input':raise Unsupported('expected typed input node')
    return (node.data[0],node.data[1],node.width)


def selector_inputs(roots,work):
    """Exact input identities; include whole input words for conservative support."""
    selected=set();seen=set();conditions=set();pending=list(roots)
    while pending:
        node=pending.pop()
        if id(node) in seen:continue
        seen.add(id(node));work.add(operations=1)
        if node.op=='mux':
            todo=[node.args[0]]
            while todo:
                condition=todo.pop()
                if id(condition) in conditions:continue
                conditions.add(id(condition));work.add(operations=1)
                if condition.op=='input':selected.add(input_key(condition))
                todo.extend(condition.args)
        pending.extend(node.args)
    return sorted(selected)


def constant_value(node,args):
    op,width=node.op,node.width
    if op=='const':value=node.data[0]
    elif op=='+':value=args[0]+args[1]
    elif op=='-':value=args[0]-args[1]
    elif op=='*':value=args[0]*args[1]
    elif op=='&':value=args[0]&args[1]
    elif op=='|':value=args[0]|args[1]
    elif op=='^':value=args[0]^args[1]
    elif op=='unary~':value=~args[0]
    elif op=='unary-':value=-args[0]
    elif op in ('unary+','trunc','zext'):value=args[0]
    elif op=='sext':
        w=node.args[0].width
        value=args[0]-(1<<w) if args[0]&(1<<(w-1)) else args[0]
    elif op=='mux':value=args[1] if args[0] else args[2]
    elif op=='shl':value=args[0]<<args[1] if args[1]<width else 0
    elif op=='lshr':value=args[0]>>min(args[1],width)
    elif op=='ashr':
        value=args[0]-(1<<width) if args[0]&(1<<(width-1)) else args[0]
        value >>= min(args[1],width)
    elif op=='slice':value=args[0]>>node.data[1]
    elif op=='concat':
        value=0
        for child,arg in zip(node.args,args):value=(value<<child.width)|arg
    elif op=='repeat':
        value=0
        for _ in range(node.data[0]):value=(value<<node.args[0].width)|args[0]
    else:raise Unsupported('unknown constant typed operation '+op)
    return value&((1<<width)-1)


class Specializer:
    def __init__(self,assignment,limits,work):
        self.assignment=assignment;self.limits=limits;self.work=work;self.memo={}

    def make(self,op,width,args=(),data=()):
        self.work.add(nodes=1)
        return base.Node(op,width,tuple(args),tuple(data))

    def visit(self,node,depth=1):
        self.limits.depth(depth)
        key=id(node)
        if key in self.memo:return self.memo[key]
        self.work.add(operations=1)
        if node.op=='input':
            assignment=self.assignment.get(input_key(node))
            value=node if assignment is None else self.make('const',node.width,data=(assignment,))
        elif node.op=='const':value=node
        elif node.op=='mux':
            condition=self.visit(node.args[0],depth+1)
            if condition.op!='const':
                # Every condition dependency was included in the partition.
                raise Unsupported('selector partition left a nonconstant condition')
            value=self.visit(node.args[1] if condition.data[0] else node.args[2],depth+1)
            if value.width!=node.width:raise Unsupported('typed mux branch width differs')
        else:
            children=tuple(self.visit(c,depth+1) for c in node.args)
            if all(c.op=='const' for c in children):
                if node.op=='repeat':self.work.add(operations=node.data[0])
                value=self.make('const',node.width,data=(constant_value(node,[c.data[0] for c in children]),))
            elif all(a is b for a,b in zip(children,node.args)):value=node
            else:value=self.make(node.op,node.width,children,node.data)
        self.memo[key]=value
        return value


class Normalizer(base.Normalizer):
    def __init__(self,limits,work):
        self.work=work;self.charged_ops=0;self.charged_nodes=0;self.owned=[]
        super().__init__(limits)

    def budget(self):
        super().budget()
        count=len(self.forms)+len(self.atoms)
        self.work.add(operations=self.operations-self.charged_ops,nodes=count-self.charged_nodes)
        self.charged_ops=self.operations;self.charged_nodes=count

    def normalize(self,node,depth=1):
        self.limits.depth(depth)
        key=id(node)
        if key in self.memo:return self.memo[key]
        if node.op=='shl' and node.args[1].op=='const':
            amount=node.args[1].data[0]
            if node.args[0].width!=node.width:raise Unsupported('left shift operand width mismatch')
            if amount>=node.width:
                result=self.form(node.width,{})
            else:
                factor=base.Node('const',node.width,data=(1<<amount,))
                multiplied=base.Node('*',node.width,(node.args[0],factor))
                # v6 memo keys are object IDs: retain transformed nodes so IDs
                # cannot be recycled during this branch's normalization.
                self.owned.extend((factor,multiplied));self.work.add(nodes=2)
                result=super().normalize(multiplied,depth)
            self.memo[key]=result
            return result
        return super().normalize(node,depth)


def artifact(path):
    path=Path(path).resolve()
    return dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def check_files(left,right,**options):
    started=time.monotonic()
    result=dict(schema='polycheck-v8',status='unsupported',reason='not checked',
        reference=dict(path=str(Path(left).resolve())),candidate=dict(path=str(Path(right).resolve())),
        checker=artifact(__file__),dependencies=[artifact(base.__file__)],budgets=options,outputs=[])
    result['checker_sha256']=result['checker']['sha256']
    try:
        limits=Limits(**options);result['budgets']=vars(limits)
        data=[];modules=[]
        for endpoint,path in [('reference',left),('candidate',right)]:
            with Path(path).open('rb') as stream:payload=stream.read(limits.file_byte_limit+1)
            if len(payload)>limits.file_byte_limit:raise BudgetExceeded('file_byte_limit exceeded')
            result[endpoint]['sha256']=hashlib.sha256(payload).hexdigest();data.append(payload)
        for endpoint,alias,payload in zip(('reference','candidate'),('left','right'),data):
            module=base.Parser(payload.decode('utf-8'),limits).parse();modules.append(module)
            result[alias]=dict(result[endpoint],interface=module.ordered_interface)
        lhs,rhs=modules
        result['interface']=lhs.interface;result['ordered_interface']=lhs.ordered_interface
        if lhs.ordered_interface!=rhs.ordered_interface:
            result.update(status='not_established',reason='ordered interface mismatch')
        else:
            work=Work(limits);work.add(nodes=lhs._node_count+rhs._node_count)
            ports=lhs.interface['outputs']
            roots=[m.nets[p['name']] for m in modules for p in ports]
            selectors=selector_inputs(roots,work)
            bits=sum(s[2] for s in selectors)
            if bits>limits.selector_bit_limit:raise BudgetExceeded('selector_bit_limit exceeded')
            expected=1<<bits
            if expected>limits.branch_limit:raise BudgetExceeded('branch_limit exceeded')
            result['partition']=dict(selector_inputs=[dict(index=i,name=n,width=w) for i,n,w in selectors],
                                     selector_bits=bits,expected_branches=expected,completed_branches=0)
            branches=[]
            result['certificate']=dict(schema='typed-case-split-v8',semantics='two-state-bit-vectors',
                rule='exhaustive concrete assignments to all selector input bits, then identical typed polynomial normal forms',
                branches=branches)
            equal=[True]*len(ports)
            for values in product(*(range(1<<width) for _,_,width in selectors)):
                assignment=dict(zip(selectors,values));special=Specializer(assignment,limits,work)
                normal=Normalizer(limits,work);outputs=[]
                for index,port in enumerate(ports):
                    left_form=normal.normalize(special.visit(lhs.nets[port['name']]))
                    right_form=normal.normalize(special.visit(rhs.nets[port['name']]))
                    matched=left_form==right_form;equal[index]&=matched
                    outputs.append(dict(name=port['name'],width=port['width'],left_normal_form=left_form,
                                        right_normal_form=right_form,equal=matched))
                cert=normal.certificate();cert['outputs']=outputs
                cert['rule']+='; constant left shift is multiplication by 2**amount modulo 2**width'
                branches.append(dict(index=len(branches),assignment=[dict(index=k[0],name=k[1],width=k[2],value=v)
                               for k,v in assignment.items()],outputs=outputs,certificate=cert))
                result['partition']['completed_branches']+=1
            result['outputs']=[dict(name=p['name'],width=p['width'],equal=e) for p,e in zip(ports,equal)]
            result['work']=dict(operations=work.operations,nodes=work.nodes)
            proved=bool(ports) and all(equal) and len(branches)==expected
            result.update(status='proved' if proved else 'not_established',
                          reason='all outputs match in every exhaustive selector branch' if proved else
                          'at least one branch normal form differs or no outputs; equivalence not established')
    except (BudgetExceeded,RecursionError) as exc:
        result.update(status='budget_exceeded',reason=str(exc))
    except (Unsupported,OSError,UnicodeError,ValueError,TypeError) as exc:
        result.update(status='unsupported',reason=str(exc))
    result['seconds']=time.monotonic()-started
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--left',required=True,type=Path);parser.add_argument('--right',required=True,type=Path)
    parser.add_argument('--out',type=Path)
    for name,value in vars(Limits()).items():parser.add_argument('--'+name.replace('_','-'),type=int,default=value)
    args=vars(parser.parse_args());left,right,out=(args.pop(k) for k in ('left','right','out'))
    if out:
        out.parent.mkdir(parents=True,exist_ok=True)
        try:
            with out.open('x') as stream:
                json.dump(dict(schema='polycheck-v8',status='running',reference=str(left),candidate=str(right)),stream)
        except FileExistsError:parser.error(f'refusing to overwrite existing evidence: {out}')
    result=check_files(left,right,**args);payload=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if out:
        temporary=None
        try:
            with tempfile.NamedTemporaryFile(mode='w',dir=out.parent,prefix=out.name+'.',suffix='.tmp',delete=False) as stream:
                temporary=Path(stream.name);stream.write(payload)
            temporary.replace(out)
        finally:
            if temporary is not None and temporary.exists():temporary.unlink()
    else:print(payload,end='')
    return 0 if result['status']=='proved' else 1


if __name__=='__main__':raise SystemExit(main())
