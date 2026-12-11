import itertools
import tempfile
import unittest
from pathlib import Path

from word_ir_v5 import Expr, Output, Port, Program


class WordIRTests(unittest.TestCase):
    def test_overflow_shifts_extensions_and_roundtrip(self):
        a, b = Expr('input', 3, name='a'), Expr('input', 3, name='b')
        expressions = [Expr(op, 3, (a, b)) for op in ('add', 'sub', 'mul', 'and', 'or', 'xor', 'shl', 'lshr', 'ashr')]
        expressions += [Expr('sext', 5, (a,)), Expr('zext', 5, (a,)), Expr('slice', 2, (a,), value=1),
                        Expr('concat', 6, (a, b)), Expr('not', 3, (a,)),
                        Expr('mux', 3, (Expr('slice', 1, (b,), value=0), a, b))]
        p = Program((Port('a', 3, True), Port('b', 3)), tuple(Output('y'+str(i), e) for i, e in enumerate(expressions)))
        self.assertEqual(Program.from_dict(p.to_dict()), p)
        for x, y in itertools.product(range(8), repeat=2):
            signed = x if x < 4 else x-8
            expected = [x+y, x-y, x*y, x&y, x|y, x^y, x<<y, x>>y, signed>>y,
                        signed, x, x>>1, (x<<3)|y, ~x, x if y&1 else y]
            self.assertEqual(list(p.evaluate({'a': x, 'b': y}).values()),
                             [v & ((1 << e.width)-1) for v, e in zip(expected, expressions)])

    def test_rejects_wrong_width_and_implicit_sign_conversions(self):
        a, b = Expr('input', 3, name='a'), Expr('input', 2, name='b')
        invalid = [Expr('add', 3, (a, b)), Expr('mul', 4, (a, a)), Expr('slice', 3, (a,), value=1),
                   Expr('slice', 1, (a,), value=-1), Expr('sext', 2, (a,)), Expr('zext', 2, (a,)),
                   Expr('mux', 3, (b, a, a)), Expr('const', 3, value=8), Expr('const', 3, value=-1),
                   Expr('signed', 3, (a,)), Expr('input', 4, name='a')]
        for expr in invalid:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                Program((Port('a', 3), Port('b', 2)), (Output('y', expr),)).validate()

    def test_verilog_is_sized_escaped_and_dag_shared(self):
        a = Expr('input', 4, name='input.with.dot')
        shared = Expr('add', 4, (a, Expr('const', 4, value=3)))
        p = Program((Port('input.with.dot', 4, True),),
                    (Output('out[0]', Expr('concat', 8, (shared, shared))),
                     Output('signed_out', Expr('ashr', 4, (shared, Expr('const', 2, value=1))), True)))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'out.v'
            p.write_verilog(path, top='top.mod')
            text = path.read_text()
        self.assertIn('module \\top.mod ', text)
        self.assertIn('\\input.with.dot ', text)
        self.assertEqual(text.count(' + '), 1)
        self.assertIn('$signed(', text)
        self.assertIn("4'h3", text)

    def test_rejects_identifier_injection_and_interface_duplicates(self):
        for name in ('a b', 'a\nb', '', 'a\\b'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                Program((Port(name, 1),), ()).validate()
        with self.assertRaises(ValueError):
            Program((Port('a', 1), Port('a', 1)), ()).validate()


if __name__ == '__main__':
    unittest.main()
