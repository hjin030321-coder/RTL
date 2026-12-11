"""Checkpoint/arrival baseline: typed semantics, provenance, and bounded work."""
import ast
from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest

from word_ir_v5 import Expr, Output, Port, Program
from polycheck_v8 import check_files

try:
    import baseline_v9 as baseline
except ImportError:
    baseline = None


def fixture(width, names='abcd'):
    values = {n: Expr('input', width, name=n) for n in names}
    return values, tuple(Port(n, width) for n in names)


def binary(op, width, *terms):
    value = terms[0]
    for term in terms[1:]:
        value = Expr(op, width, (value, term))
    return value


def overlap(width):
    v, ports = fixture(width)
    mul = lambda a, b: binary('mul', width, v[a], v[b])
    ab, ac, bd = mul('a', 'b'), mul('a', 'c'), mul('b', 'd')
    return Program(ports, (Output('y0', binary('add', width, ab, ac, bd)),
                           Output('y1', binary('add', width, ab, bd))))


def mux_program(width):
    v, ports = fixture(width, ('a0', 'a1', 'b0', 'b1', 'k'))
    s = Expr('input', 1, name='s')
    mul = lambda n: binary('mul', width, v[n], v['k'])
    arms = [binary('add', width, mul(a), mul(b)) for a, b in
            [('a0', 'a1'), ('b0', 'b1')]]
    return Program(ports + (Port('s', 1),),
                   (Output('y', Expr('mux', width, (s, *arms))),))


def constant_program(width=4):
    v, ports = fixture(width, 'xz')
    term = lambda n, c: binary('mul', width, v[n], Expr('const', width, value=c))
    return Program(ports, tuple(Output('y' + str(i), binary('add', width,
                   term('x', c), term('z', c))) for i, c in enumerate((7, 9))))


class BaselineTests(unittest.TestCase):
    def optimize(self, source, **options):
        self.assertIsNotNone(baseline, 'baseline_v9 is not implemented')
        result = baseline.optimize(source, **options)
        self.assertEqual(result['candidates'][0]['name'], 'source')
        self.assertEqual(result['candidates'][0]['program'], source)
        self.assertTrue(result['requires_equivalence_validation'])
        self.assertFalse(result['stats']['mapping_feedback_used'])
        self.assertFalse(result['stats']['egraph_used'])
        self.assertTrue(result['stats']['source_only'])
        json.dumps(result['stats'], allow_nan=False)
        return result

    def candidate(self, result, name):
        return next(c['program'] for c in result['candidates']
                    if name == c['name'] or name in c.get('aliases', []))

    def independent_proof(self, left, right):
        with tempfile.TemporaryDirectory() as folder:
            a, b = Path(folder) / 'left.v', Path(folder) / 'right.v'
            left.write_verilog(a)
            right.write_verilog(b)
            result = check_files(a, b)
            self.assertEqual(result['status'], 'proved', result)

    def test_retains_every_rules_prefix_and_constant_shared_sum(self):
        source = constant_program()
        result = self.optimize(source)
        expected = ['source', 'multipass', 'local_rules', 'gauss_rules', 'final_multipass']
        self.assertEqual([s['name'] for s in result['stats']['stages'][:5]], expected)
        for name in expected:
            self.candidate(result, name)
        local = self.candidate(result, 'local_rules')
        final = self.candidate(result, 'final_multipass')
        t = binary('add', 4, *[Expr('input', 4, name=n) for n in 'xz'])
        y0, y1 = [o.expr for o in local.outputs]
        self.assertEqual(y0.op, 'sub')
        self.assertIn(t, y0.args)
        self.assertIn(t, y1.args)
        self.assertNotEqual(local, final)
        self.independent_proof(source, local)

    def test_reassociation_reuses_other_output_sum_and_delays_late_term(self):
        source = overlap(3)
        result = self.optimize(source, arrivals={'c': 6})
        candidate = self.candidate(result, 'source_arrival')
        shared = candidate.outputs[1].expr
        self.assertIn(shared, candidate.outputs[0].expr.args)
        late = binary('mul', 3, Expr('input', 3, name='a'), Expr('input', 3, name='c'))
        self.assertEqual(candidate.outputs[0].expr.args, (shared, late))
        self.assertLess(baseline.program_metrics(candidate, {'c': 6})['arrival'],
                        baseline.program_metrics(source, {'c': 6})['arrival'])
        self.assertLess(baseline.program_metrics(candidate)['nodes'],
                        baseline.program_metrics(source)['nodes'])
        self.independent_proof(source, candidate)

    def test_arrivals_change_tree_without_duplicating_protected_shared_atom(self):
        v, ports = fixture(3, 'abcde')
        shared = binary('add', 3, v['a'], v['b'])
        source = Program(ports, (Output('y', binary('add', 3, shared, v['c'], v['d'], v['e'])),
                                 Output('z', binary('mul', 3, shared, v['e']))))
        zero = self.candidate(self.optimize(source), 'source_arrival')
        late = self.candidate(self.optimize(source, arrivals={'c': 20}), 'source_arrival')
        self.assertNotEqual(zero, late)
        self.assertIn(v['c'], late.outputs[0].expr.args)
        self.assertEqual(late.outputs[1].expr.args[0], shared)
        self.assertIn(shared, baseline._nodes(late))
        self.independent_proof(source, late)

    def test_mux_arm_checkpoints_preserve_partial_factoring(self):
        source = mux_program(3)
        result = self.optimize(source)
        partials = [c for c in result['candidates'] if c['name'].startswith('mux_arm_')]
        self.assertEqual(len(partials), 2)
        for c in partials:
            root = c['program'].outputs[0].expr
            self.assertEqual(root.op, 'mux')
            self.assertEqual(sorted(a.op for a in root.args[1:]), ['add', 'mul'])
            self.assertEqual(c['proxy']['mul_nodes'], 3)
            self.independent_proof(source, c['program'])

    def test_independent_checker_proves_all_candidates_at_two_and_three_bits(self):
        for width in (2, 3):
            v, ports = fixture(width)
            ar, ai, wr, wi = [v[n] for n in 'abcd']
            mul = lambda a, b: binary('mul', width, a, b)
            gauss = Program(ports, (
                Output('re', binary('sub', width, mul(ar, wr), mul(ai, wi))),
                Output('im', binary('add', width, mul(ar, wi), mul(ai, wr)))))
            c = (1 << width) - 1
            constants = Program(ports, (Output('y', binary('mul', width,
                binary('add', width, ar, ai), Expr('const', width, value=c))),))
            for source in (overlap(width), mux_program(width), gauss, constants):
                result = self.optimize(source, max_candidates=100)
                for candidate in result['candidates']:
                    self.independent_proof(source, candidate['program'])
            result = self.optimize(overlap(width), arrivals={'c': 6})
            for values in product(range(1 << width), repeat=4):
                inputs = dict(zip('abcd', values))
                wanted = overlap(width).evaluate(inputs)
                for candidate in result['candidates']:
                    self.assertEqual(candidate['program'].evaluate(inputs), wanted)

    def test_typed_boundaries_are_preserved_and_wrong_width_proof_is_rejected(self):
        for width in (2, 3):
            v, ports = fixture(width, 'abc')
            ext = lambda x: Expr('zext', width + 1, (x,))
            source = Program(ports, (Output('y', binary('mul', width + 1,
                binary('add', width + 1, ext(v['a']), ext(v['b'])), ext(v['c']))),))
            bad = Program(ports, (Output('y', binary('mul', width + 1,
                ext(binary('add', width, v['a'], v['b'])), ext(v['c']))),))
            for candidate in self.optimize(source)['candidates']:
                self.independent_proof(source, candidate['program'])
            with tempfile.TemporaryDirectory() as folder:
                a, b = Path(folder) / 'left.v', Path(folder) / 'right.v'
                source.write_verilog(a)
                bad.write_verilog(b)
                self.assertEqual(check_files(a, b)['status'], 'not_established')
            malformed = replace(source, outputs=(Output('y', Expr('add', width,
                                      (v['a'], ext(v['b'])))),))
            with self.assertRaises(ValueError):
                baseline.optimize(malformed)

    def test_candidate_cap_is_fixed_order_and_full_pool_is_accounted(self):
        source = mux_program(3)
        full = self.optimize(source, max_candidates=100)
        for cap in (1, 2, 3, 8):
            result = self.optimize(source, max_candidates=cap)
            self.assertEqual(result['candidates'], full['candidates'][:cap])
            stats = result['stats']
            self.assertEqual(stats['candidate_pool'], len(full['candidates']))
            self.assertEqual(stats['candidate_cap_excluded'], max(0, len(full['candidates']) - cap))
            self.assertEqual(stats['excluded_candidate_names'],
                             [c['name'] for c in full['candidates'][cap:]])
            self.assertEqual(len(stats['uncapped_candidates']), len(full['candidates']))
            self.assertEqual(stats['work'], full['stats']['work'])
        second = self.optimize(source, max_candidates=100)
        self.assertEqual(second['candidates'], full['candidates'])

    def test_budget_and_input_validation_fail_closed(self):
        source = overlap(3)
        result = self.optimize(source, node_limit=1)
        self.assertEqual(len(result['candidates']), 1)
        self.assertEqual(result['stats']['stop_reason'], 'source_node_limit')
        self.assertEqual(result['stats']['work'], 0)
        for kwargs in ({'arrivals': {'unknown': 1}}, {'arrivals': {'a': -1}},
                       {'arrivals': {'a': True}}, {'arrivals': {'a': 1.5}},
                       {'node_limit': True}, {'node_limit': 0},
                       {'max_candidates': True}, {'max_candidates': 0}):
            with self.assertRaises(ValueError):
                baseline.optimize(source, **kwargs)

    def test_node_limit_rejects_expanding_stage_and_preserves_prior_checkpoints(self):
        v, ports = fixture(3, 'x')
        source = Program(ports, (Output('y', binary('mul', 3, v['x'],
                                  Expr('const', 3, value=7))),))
        result = self.optimize(source, node_limit=3)
        local = next(s for s in result['stats']['stages'] if s['name'] == 'local_rules')
        self.assertEqual(local['status'], 'node_limit')
        self.assertIn('local_rules:node_limit', result['stats']['truncation'])
        self.candidate(result, 'multipass')
        for candidate in result['candidates']:
            self.assertLessEqual(len(baseline._nodes(candidate['program'])), 3)
            self.independent_proof(source, candidate['program'])

    def test_sum_template_reuse_preserves_repeated_term_multiplicity(self):
        for width in (2, 3):
            v, ports = fixture(width, 'abc')
            source = Program(ports, (
                Output('y', binary('add', width, v['a'], v['b'], v['a'], v['c'])),
                Output('z', binary('add', width, v['a'], v['a']))))
            result = self.optimize(source, arrivals={'c': 6})
            candidate = self.candidate(result, 'source_arrival')
            self.assertIn(candidate.outputs[1].expr, baseline._nodes(candidate))
            self.independent_proof(source, candidate)
            for values in product(range(1 << width), repeat=3):
                inputs = dict(zip('abc', values))
                self.assertEqual(source.evaluate(inputs), candidate.evaluate(inputs))

    def test_baseline_has_no_egraph_or_mapping_import(self):
        self.assertIsNotNone(baseline)
        tree = ast.parse(Path(baseline.__file__).read_text())
        imports = [n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)]
        imports += [a.name for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names]
        self.assertEqual([name for name in imports if 'egraph' in name or 'egglog' in name
                          or 'multipass_algebraic' in name or 'mapping' in name], [])


if __name__ == '__main__':
    unittest.main()
