"""Strong algebraic baseline: semantics, fairness, and bounded fallback."""
import itertools
import json
from pathlib import Path
import random
import tempfile
import unittest

from word_ir_v5 import Expr, Output, Port, Program
from word_egraph_v5 import peephole, proxy
from polycheck_v6 import check_files

try:
    from multipass_algebraic_v7 import optimize
except ImportError:
    optimize = None


def fixture(width, names='abcd'):
    values = {n: Expr('input', width, name=n) for n in names}
    return values, lambda e: Program(tuple(Port(n, width) for n in names), (Output('y', e),))


def binary(op, width, *args):
    assert len(args) >= 2
    result = args[0]
    for arg in args[1:]:
        result = Expr(op, width, (result, arg))
    return result


class MultipassTests(unittest.TestCase):
    def result(self, program, **kwargs):
        self.assertIsNotNone(optimize, 'multipass algebraic baseline not implemented')
        result = optimize(program, **kwargs)
        self.assertEqual(result['candidates'][0]['program'], program)
        self.assertLessEqual(len(result['candidates']), 2)
        return result, result['candidates'][-1]['program']

    def independent_proof(self, left, right):
        with tempfile.TemporaryDirectory() as temp:
            a, b = Path(temp)/'a.v', Path(temp)/'b.v'
            left.write_verilog(a); right.write_verilog(b)
            report = check_files(a, b)
            self.assertEqual(report['status'], 'proved', report.get('reason'))

    def test_interleaved_factoring_beats_single_pass_exhaustively(self):
        v, make = fixture(3)
        mul = lambda x,y: binary('mul',3,v[x],v[y])
        source = make(binary('add',3,mul('a','c'),v['d'],mul('b','c')))
        self.assertEqual(proxy(peephole(source))['mul_nodes'], 2)
        result, transformed = self.result(source)
        self.assertEqual(proxy(transformed)['mul_nodes'], 1)
        self.assertGreater(result['stats']['factorings_committed'],0)
        for values in itertools.product(range(8),repeat=4):
            inputs=dict(zip('abcd',values))
            self.assertEqual(source.evaluate(inputs),transformed.evaluate(inputs))
        self.independent_proof(source,transformed)

    def test_global_frequency_is_considered_before_factoring_add_subtrees(self):
        v, make = fixture(8,'abcde')
        mul=lambda x,y:binary('mul',8,v[x],v[y])
        source=make(binary('add',8,mul('a','b'),mul('a','c'),mul('b','d'),mul('b','e')))
        result,transformed=self.result(source)
        nodes=transformed.to_dict()['nodes']
        self.assertEqual(proxy(transformed)['mul_nodes'],2)
        # b occurs three times globally; prematurely taking a would leave three multipliers.
        self.assertTrue(any(n['op']=='mul' and any(nodes[i]['op']=='input' and nodes[i]['name']=='b'
                                                 for i in n['args']) for n in nodes))
        self.independent_proof(source,transformed)

    def test_competing_factors_tie_break_is_deterministic_under_permutation(self):
        v,make=fixture(4)
        terms=[binary('mul',4,v['a'],v['b']),binary('mul',4,v['a'],v['c']),binary('mul',4,v['b'],v['d'])]
        signatures=[]
        for perm in itertools.permutations(terms):
            source=make(binary('add',4,*perm))
            _,transformed=self.result(source)
            signatures.append(transformed.to_dict())
            self.independent_proof(source,transformed)
        self.assertTrue(all(s==signatures[0] for s in signatures))

    def test_mul_reassociation_and_subtraction_preserve_modular_overflow(self):
        v,make=fixture(3)
        first=binary('mul',3,v['a'],v['b'],v['c'])
        second=binary('mul',3,v['c'],v['b'],v['d'])
        source=make(binary('sub',3,first,second))
        _,transformed=self.result(source)
        self.assertLess(proxy(transformed)['mul_nodes'],proxy(source)['mul_nodes'])
        for values in itertools.product(range(8),repeat=4):
            inputs=dict(zip('abcd',values))
            self.assertEqual(source.evaluate(inputs),transformed.evaluate(inputs))
        self.independent_proof(source,transformed)

    def test_truncation_extension_and_mux_boundaries_are_not_crossed(self):
        v,make=fixture(4)
        def sliced(x):return Expr('slice',2,(x,),value=0)
        left=Expr('zext',4,(sliced(binary('mul',4,v['a'],v['c'])),))
        right=Expr('sext',4,(sliced(binary('mul',4,v['b'],v['c'])),))
        selector=sliced(v['d'])
        selector=Expr('slice',1,(selector,),value=0)
        root=Expr('mux',4,(selector,left,right))
        source=make(binary('add',4,root,left,right))
        _,transformed=self.result(source)
        self.assertEqual(proxy(transformed)['mul_nodes'],2)
        self.assertEqual(proxy(transformed)['op_counts']['mux'],1)
        rng=random.Random(7101)
        for _ in range(200):
            inputs={n:rng.randrange(16) for n in 'abcd'}
            self.assertEqual(source.evaluate(inputs),transformed.evaluate(inputs))
        self.independent_proof(source,transformed)

    def test_budgets_return_a_completed_checkpoint_with_original_fallback(self):
        v,make=fixture(8)
        source=make(binary('add',8,binary('mul',8,v['a'],v['c']),v['d'],binary('mul',8,v['b'],v['c'])))
        for kwargs,stop in [({'passes':0},'pass_limit'),({'node_limit':1},'source_node_limit'),
                            ({'term_limit':2},'term_limit'),({'rewrite_limit':0},'rewrite_limit')]:
            result,transformed=self.result(source,**kwargs)
            self.assertEqual(transformed,source)
            self.assertEqual(result['stats']['stop_reason'],stop)
            self.assertEqual(result['stats']['passes_completed'],0)
        result,transformed=self.result(source,max_candidates=1)
        self.assertEqual(transformed,source)
        self.assertEqual(result['stats']['candidate_cap_excluded'],1)
        for key in ('passes','node_limit','term_limit','rewrite_limit','max_candidates'):
            with self.assertRaises(ValueError):optimize(source,**{key:True})
        malformed=make(Expr('add',8,(v['a'],Expr('const',4,value=0))))
        with self.assertRaises(ValueError):optimize(malformed)

    def test_shared_outputs_constants_and_random_trees(self):
        rng=random.Random(7111)
        for width in (2,8,16,32):
            v,make=fixture(width)
            pool=list(v.values())+[Expr('const',width,value=x) for x in (0,1,(1<<width)-1)]
            for _ in range(30):
                pool.append(binary(rng.choice(('add','sub','mul')),width,rng.choice(pool),rng.choice(pool)))
            source=Program(make(pool[-1]).inputs,(Output('y',pool[-1]),Output('z',pool[-1])))
            result,transformed=self.result(source)
            self.assertEqual(transformed.outputs[0].expr,transformed.outputs[1].expr)
            for _ in range(100):
                inputs={n:rng.randrange(1<<width) for n in 'abcd'}
                self.assertEqual(source.evaluate(inputs),transformed.evaluate(inputs))
            self.independent_proof(source,transformed)
            json.dumps(result['stats'],allow_nan=False)


if __name__=='__main__': unittest.main()
