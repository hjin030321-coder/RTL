"""Representation and behavioral regressions for the v10 extraction repair."""
from dataclasses import FrozenInstanceError, replace
import itertools
import unittest

from word_ir_v5 import Expr, Port, Output, Program
import word_egraph_v8 as frozen
try:
    import word_egraph_v10 as engine
except ModuleNotFoundError:
    engine = None


def fixture():
    v = {n: Expr('input', 3, name=n) for n in 'abcd'}
    b = lambda op, x, y: Expr(op, 3, (x, y))
    make = lambda *xs: Program(tuple(Port(n, 3) for n in 'abcd'),
                               tuple(Output('y'+str(i), x) for i, x in enumerate(xs)))
    return v, b, make


class RepresentationTests(unittest.TestCase):
    def setUp(self):
        self.assertIsNotNone(engine, 'v10 engine is missing')

    def test_cached_hash_preserves_structural_equality_and_json(self):
        v, b, make = fixture()
        source = make(b('add', b('mul', v['a'], v['c']), b('mul', v['b'], v['c'])))
        arena = engine.ExpressionArena()
        cached = arena.program(source)
        self.assertEqual(source, cached)
        self.assertEqual(cached, source)
        self.assertEqual(source.to_dict(), cached.to_dict())
        a, c = source.outputs[0].expr, cached.outputs[0].expr
        self.assertEqual(hash(a), hash(c))
        self.assertEqual({a: 7}[c], 7)
        self.assertEqual({c: 9}[a], 9)
        self.assertIs(arena.intern(replace(a)), c)
        self.assertIs(arena.intern(replace(v['c'])), cached.outputs[0].expr.args[0].args[1])
        for attr in ('width', '_cached_hash'):
            with self.assertRaises(FrozenInstanceError):setattr(c, attr, 12)
        with self.assertRaises(FrozenInstanceError):del c._cached_hash
        for values in itertools.product(range(8), repeat=3):
            env = dict(zip('abc', values), d=0)
            self.assertEqual(source.evaluate(env), cached.evaluate(env))

    def test_shared_deep_dag_does_not_rehash_an_expanded_tree(self):
        x = Expr('input', 8, name='x')
        for _ in range(80):x = Expr('add', 8, (x, x))
        source = Program((Port('x', 8),), (Output('y', x),))
        cached = engine.ExpressionArena().program(source)
        self.assertEqual(len(cached.to_dict()['nodes']), 81)
        self.assertEqual(cached.evaluate({'x': 123}), {'y': 0})
        self.assertIsInstance(hash(cached.outputs[0].expr), int)

    def test_intern_key_includes_width_value_name_and_argument_order(self):
        arena = engine.ExpressionArena()
        variants = [Expr('input', 3, name='a'), Expr('input', 4, name='a'),
                    Expr('input', 3, name='b'), Expr('const', 3, value=1), Expr('const', 3, value=2)]
        values = [arena.intern(x) for x in variants]
        self.assertEqual(len(set(values)), len(values))
        a, b = values[0], values[2]
        self.assertIsNot(arena.make('sub', 3, (a,b)), arena.make('sub', 3, (b,a)))


class ParityTests(unittest.TestCase):
    def test_frozen_candidate_order_signatures_and_scores(self):
        self.assertIsNotNone(engine, 'v10 engine is missing')
        v,b,make=fixture()
        ab,ac,bd=b('mul',v['a'],v['b']),b('mul',v['a'],v['c']),b('mul',v['b'],v['d'])
        cases=[make(b('add',ac,b('mul',v['b'],v['c']))),
               make(b('mul',v['a'],Expr('const',3,value=7))),
               make(b('add',b('add',ab,ac),bd),b('add',ab,bd))]
        s=Expr('input',1,name='s')
        mux=make(Expr('mux',3,(s,ac,b('mul',v['b'],v['c']))))
        cases.append(Program(mux.inputs+(Port('s',1),),mux.outputs))
        for p in cases:
            with self.subTest(program=p.to_dict()):
                opts=dict(profile='extended',rounds=2,max_candidates=8,beam=8,arrivals={'c':3})
                before=frozen.optimize(p,**opts)
                phases=[]
                after=engine.optimize(p,progress=lambda e,snapshot=None:phases.append(e),**opts)
                def signatures(result):
                    return [(c['name'],c['program'].to_dict(),c['proxy'],c['extraction']) for c in result['candidates']]
                self.assertEqual(signatures(before),signatures(after))
                self.assertEqual(before['egraph'],after['egraph'])
                for key in ('extraction_work','extraction_iterations','rounds_completed','candidate_pool','accepted_native_nodes'):
                    self.assertEqual(before['stats'][key],after['stats'][key],key)
                self.assertEqual(after['stats']['extraction_strategy'],'final_snapshot_cached_dag')
                self.assertEqual([(e['phase'],e['boundary']) for e in phases].count(('extract','begin')),1)
                for c in after['candidates']:
                    for row in itertools.product(range(2),repeat=len(p.inputs)):
                        env=dict(zip((i.name for i in p.inputs),row))
                        self.assertEqual(c['program'].evaluate(env),p.evaluate(env))


if __name__=='__main__':unittest.main()
