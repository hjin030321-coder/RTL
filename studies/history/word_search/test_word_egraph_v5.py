import itertools
import copy
import hashlib
import json
import random
import unittest

from word_ir_v5 import Expr, Output, Port, Program
from word_egraph_v5 import optimize, peephole, proxy
import word_egraph_v5


def fixture(width, op='add', reverse=False):
    a, b, c = (Expr('input', width, name=n) for n in ('a', 'b', 'c'))
    left = Expr('mul', width, (c, a) if reverse else (a, c))
    right = Expr('mul', width, (b, c))
    return Program(tuple(Port(n, width) for n in ('a', 'b', 'c')),
                   (Output('y', Expr(op, width, (left, right))),))


class WordEGraphTests(unittest.TestCase):
    def test_registered_rules_and_candidate_native_membership_are_auditable(self):
        program = fixture(3)
        for profile in ('none', 'algebraic'):
            result = optimize(program, profile=profile, rounds=3)
            rules = result['egraph']['registered_rules']
            self.assertEqual(result['stats']['registered_rule_count'], len(rules))
            self.assertEqual(result['stats']['peephole_passes'], 0)
            self.assertEqual(bool(rules), profile == 'algebraic')
            self.assertEqual(result['egraph']['registered_rules_sha256'],
                             hashlib.sha256('\n'.join(rules).encode()).hexdigest())
            for candidate in result['candidates']:
                checked = word_egraph_v5.check_word_membership_v5(candidate['program'], result['egraph'])
                self.assertEqual(checked['output_eclasses'], result['egraph']['roots'])
        invalid = Program(program.inputs, (Output('y', Expr('const', 3, value=7)),))
        with self.assertRaisesRegex(ValueError, 'member|constructor'):
            word_egraph_v5.check_word_membership_v5(invalid, result['egraph'])
        tampered = copy.deepcopy(result['egraph'])
        tampered['roots'][0] = 'W3-nonexistent'
        with self.assertRaisesRegex(ValueError, 'output|root'):
            word_egraph_v5.check_word_membership_v5(program, tampered)

    def test_native_identities_and_associativity_exhaustive(self):
        for width in (2, 3):
            a, b, c = (Expr('input', width, name=n) for n in ('a', 'b', 'c'))
            zero, one = Expr('const', width, value=0), Expr('const', width, value=1)
            expressions = [Expr('add', width, (a, zero)), Expr('mul', width, (one, b)),
                           Expr('sub', width, (c, c)), Expr('mul', width, (a, zero))]
            expressions.extend(Expr(op, width, (Expr(op, width, (a, b)), c)) for op in ('add', 'mul'))
            p = Program(tuple(Port(n, width) for n in ('a', 'b', 'c')),
                        tuple(Output('y'+str(i), e) for i, e in enumerate(expressions)))
            result = optimize(p, profile='algebraic', rounds=3)
            for values in itertools.product(range(1 << width), repeat=3):
                inputs = dict(zip(('a', 'b', 'c'), values))
                expected = p.evaluate(inputs)
                for candidate in result['candidates']:
                    self.assertEqual(candidate['program'].evaluate(inputs), expected)
            self.assertTrue(any(candidate['proxy']['op_nodes'] <= 4 for candidate in result['candidates']))

    def test_native_factoring_is_exhaustively_equivalent_at_small_widths(self):
        for width, op, reverse in itertools.product((2, 3), ('add', 'sub'), (False, True)):
            p = fixture(width, op, reverse)
            result = optimize(p, profile='algebraic', rounds=3)
            self.assertEqual(result['stats']['engine'], 'egglog-native')
            self.assertGreater(result['stats']['rounds_attempted'], 0)
            self.assertEqual(result['candidates'][0]['program'], p)
            self.assertTrue(any(c['proxy']['mul_nodes'] == 1 for c in result['candidates']))
            json.dumps(result['egraph'])
            programs = [c['program'] for c in result['candidates']] + [peephole(p)]
            for values in itertools.product(range(1 << width), repeat=3):
                inputs = dict(zip(('a', 'b', 'c'), values))
                expected = p.evaluate(inputs)
                for candidate in programs:
                    self.assertEqual(candidate.evaluate(inputs), expected)

    def test_w8_overflow_and_explicit_truncation_boundary(self):
        p = fixture(8)
        a, b, c = (Expr('input', 8, name=n) for n in ('a', 'b', 'c'))
        narrow = Expr('add', 4, (Expr('slice', 4, (Expr('mul', 8, (a, c)),), value=0),
                                 Expr('slice', 4, (Expr('mul', 8, (b, c)),), value=0)))
        p = Program(p.inputs, p.outputs + (Output('narrow', narrow),))
        result = optimize(p, profile='algebraic')
        rng = random.Random(13)
        for _ in range(256):
            inputs = {n: rng.randrange(256) for n in ('a', 'b', 'c')}
            for candidate in result['candidates']:
                self.assertEqual(candidate['program'].evaluate(inputs), p.evaluate(inputs))
        self.assertEqual(peephole(p).outputs[1].expr.op, 'add')
        widths = {entry['width'] for entry in result['egraph']['constructors'].values()}
        self.assertEqual(widths, {4, 8})

    def test_none_and_snapshot_cap_record_actual_work(self):
        p = fixture(3)
        none = optimize(p, profile='none')
        self.assertEqual(none['stats']['rounds_attempted'], 0)
        self.assertEqual(len(none['candidates']), 1)
        capped = optimize(p, profile='algebraic', node_limit=none['stats']['seed_nodes'], rounds=4)
        self.assertEqual(capped['stats']['rounds_attempted'], 1)
        self.assertEqual(capped['stats']['rounds_completed'], 0)
        self.assertIn('native_node_limit', capped['stats']['truncation'])
        self.assertEqual(capped['egraph']['nodes'], none['egraph']['nodes'])
        with self.assertRaises(ValueError):
            optimize(p, profile='algebraic', node_limit=1)

    def test_depth_candidate_balances_and_cost_counts_shared_dag_once(self):
        a, b, c, d = (Expr('input', 8, name=n) for n in 'abcd')
        add = lambda a, b: Expr('add', 8, (a, b))
        chain = add(add(add(a, b), c), d)
        p = Program(tuple(Port(n, 8) for n in 'abcd'), (Output('y', chain), Output('z', chain)))
        result = optimize(p, profile='algebraic', rounds=3)
        self.assertEqual(proxy(p)['op_nodes'], 3)
        self.assertTrue(any(c['proxy']['depth'] < proxy(p)['depth'] for c in result['candidates']))
        self.assertLessEqual(len(result['candidates']), 6)
        self.assertEqual(result['stats']['candidates'], len(result['candidates']))


if __name__ == '__main__':
    unittest.main()
