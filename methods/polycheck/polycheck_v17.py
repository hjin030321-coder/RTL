#!/usr/bin/env python3
"""Typed v17 equivalence check over exact, unmodified Verilog source bytes.

Extends the frozen v11 normalization with logical nonzero/reduction semantics
and bounded selector partition or typed structural MUX congruence. Parser, elaborator
and normalizer remain trusted; unsupported or over-budget inputs fail closed.
No global mutation of historical checker modules is performed. Source inputs
are read exactly as supplied, under two-state combinational semantics.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import product
import json
from pathlib import Path
import tempfile
import time

import polycheck_v6 as base

import polycheck_v8 as v8
import polycheck_core_v17 as core
import polycheck_core_v11 as previous_core

Unsupported = base.Unsupported
BudgetExceeded = base.BudgetExceeded
Limits = v8.Limits
Work = v8.Work
Specializer = core.Specializer
Parser = core.Parser
evaluate = core.evaluate
selector_inputs = v8.selector_inputs
Normalizer = core.Normalizer


def artifact(path):
    path=Path(path).resolve()
    return dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def check_files(left,right,**options):
    started=time.monotonic()
    result=dict(schema='polycheck-v17',status='unsupported',reason='not checked',
        reference=dict(path=str(Path(left).resolve())),candidate=dict(path=str(Path(right).resolve())),
        checker=artifact(__file__),dependencies=[artifact(core.__file__), artifact(previous_core.__file__), artifact(core.parser_previous.__file__), artifact(v8.__file__), artifact(base.__file__)],budgets=options,outputs=[])
    result['checker_sha256']=result['checker']['sha256']
    try:
        limits=Limits(**options);result['budgets']=vars(limits)
        data=[];modules=[]
        for endpoint,path in [('reference',left),('candidate',right)]:
            with Path(path).open('rb') as stream:payload=stream.read(limits.file_byte_limit+1)
            if len(payload)>limits.file_byte_limit:raise BudgetExceeded('file_byte_limit exceeded')
            result[endpoint]['sha256']=hashlib.sha256(payload).hexdigest();data.append(payload)
        for endpoint,alias,payload in zip(('reference','candidate'),('left','right'),data):
            module=core.Parser(payload.decode('utf-8'),limits).parse();modules.append(module)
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
            structural = bits > limits.selector_bit_limit or (1 << bits) > limits.branch_limit
            expected = 1 if structural else 1 << bits
            result['partition']=dict(mode='typed-structural-mux' if structural else 'exhaustive-selectors', selector_inputs=[dict(index=i,name=n,width=w) for i,n,w in selectors],
                                     selector_bits=bits,expected_branches=expected,completed_branches=0)
            branches=[]
            result['certificate']=dict(schema='typed-structural-congruence-v17' if structural else 'typed-case-split-v17',
                mode=result['partition']['mode'],semantics='two-state-bit-vectors',
                rule=('typed structural congruence of every output, including MUX condition and both branches'
                      if structural else 'exhaustive concrete assignments to all selector input bits, then identical typed polynomial normal forms'),
                branches=branches)
            equal=[True]*len(ports)
            assignments = [{}] if structural else (dict(zip(selectors, values)) for values in
                product(*(range(1<<width) for _,_,width in selectors)))
            for assignment in assignments:
                special=Specializer(assignment,limits,work,structural_mux=structural)
                normal=Normalizer(limits,work);outputs=[]
                for index,port in enumerate(ports):
                    left_form=normal.normalize(special.visit(lhs.nets[port['name']]))
                    right_form=normal.normalize(special.visit(rhs.nets[port['name']]))
                    matched=left_form==right_form;equal[index]&=matched
                    outputs.append(dict(name=port['name'],width=port['width'],left_normal_form=left_form,
                                        right_normal_form=right_form,equal=matched))
                cert=normal.certificate();cert['outputs']=outputs
                cert['proof_mode']=result['partition']['mode']
                cert['rule']+='; constant left shift is multiplication by 2**amount modulo 2**width'
                branches.append(dict(index=len(branches),assignment=[dict(index=k[0],name=k[1],width=k[2],value=v)
                               for k,v in assignment.items()],outputs=outputs,certificate=cert))
                result['partition']['completed_branches']+=1
            result['outputs']=[dict(name=p['name'],width=p['width'],equal=e) for p,e in zip(ports,equal)]
            result['work']=dict(operations=work.operations,nodes=work.nodes)
            proved=bool(ports) and all(equal) and len(branches)==expected
            result.update(status='proved' if proved else 'not_established',
                          reason=('all outputs have identical typed structural normal forms' if structural else 'all outputs match in every exhaustive selector branch') if proved else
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
                json.dump(dict(schema='polycheck-v17',status='running',reference=str(left),candidate=str(right)),stream)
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
