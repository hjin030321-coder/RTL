import itertools
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'history' / 'word_search'))
from word_ir_v5 import Expr, Output, Port, Program
from shift import candidates
from check_source import check


def design(data_width, count_width, shift_width, output_width):
    ports = tuple(Port(name, w) for name, w in (
        ('a', data_width), ('b', data_width), ('m', count_width), ('n', count_width)))
    a, b, m, n = [Expr('input', p.width, name=p.name) for p in ports]
    def operand(x, k):
        shifted = Expr('shl', shift_width, (Expr('zext', shift_width, (x,)), k))
        return shifted if shift_width == output_width else Expr('zext', output_width, (shifted,))
    return Program(ports, (Output('y', Expr('mul', output_width, (operand(a, m), operand(b, n)))),))


class ShiftTest(unittest.TestCase):
    def test_all_inputs_and_carry(self):
        ref = design(2, 2, 5, 7)
        variants = candidates(ref)
        self.assertEqual(len(variants), 5)
        for values in itertools.product(range(4), repeat=4):
            inputs = dict(zip(('a', 'b', 'm', 'n'), values))
            for candidate in variants.values():
                self.assertEqual(ref.evaluate(inputs), candidate.evaluate(inputs))

    def test_truncated_before_widening(self):
        self.assertFalse(candidates(design(2, 2, 4, 7)))

    def test_shift_at_full_modulus(self):
        self.assertEqual(len(candidates(design(3, 2, 4, 4))), 5)

    def test_source_checker_rejects_bad_spec_and_changed_output(self):
        good = design(2, 2, 5, 7)
        self.assertEqual(check(good), 16)
        with self.assertRaises(ValueError):
            check(design(2, 2, 4, 7))
        bad = Expr('shl', 7, (good.outputs[0].expr, Expr('const', 1, value=1)))
        with self.assertRaises(ValueError):
            check(Program(good.inputs, (Output('y', bad),)))


if __name__ == '__main__':
    unittest.main()
