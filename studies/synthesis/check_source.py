"""Enumerate shift controls with symbolic data inputs in the Word IR."""
import itertools


def check(program):
    a, b, m, n = program.inputs
    output, = program.outputs
    if a.width != b.width or m.width != n.width or m.width > 6:
        raise ValueError('unexpected datapath interface')
    bound = {p.name: (1 << p.width) - 1 for p in (a, b)}
    nodes = []
    seen = set()
    def visit(e):
        if e not in seen:
            for child in e.args:
                visit(child)
            seen.add(e)
            nodes.append(e)
    visit(output.expr)
    indices = {e: i for i, e in enumerate(nodes)}
    ops = [(e, tuple(indices[k] for k in e.args)) for e in nodes]
    def exact(term, width):
        maximum = term[0]
        for name in term[1]:
            maximum *= bound[name]
        return maximum < 1 << width
    cases = 0
    for left, right in itertools.product(range(1 << m.width), range(1 << n.width)):
        values = []
        inputs = {a.name: (1, (a.name,)), b.name: (1, (b.name,)),
                  m.name: (left, ()), n.name: (right, ())}
        for e, ids in ops:
            args = [values[i] for i in ids]
            mask = (1 << e.width) - 1
            op = e.op
            if op == 'input':
                coeff, variables = inputs[e.name]
            elif op == 'const':
                coeff, variables = e.value, ()
            elif op == 'mul':
                x, y = args
                coeff, variables = x[0] * y[0], tuple(sorted(x[1] + y[1]))
            elif op == 'shl' and not args[1][1]:
                coeff = args[0][0] << args[1][0] if args[1][0] < e.width else 0
                variables = args[0][1]
            elif op == 'zext' and (e.width == e.args[0].width or exact(args[0], e.args[0].width)):
                coeff, variables = args[0]
            elif op == 'concat':
                coeff, variables = 0, ()
                remaining = e.width
                for child, (c, xs) in zip(e.args, args):
                    remaining -= child.width
                    # The high field's discarded carry, scaled by the trailing
                    # field widths, vanishes modulo the concatenation width.
                    if child.width + remaining < e.width and not exact((c, xs), child.width):
                        raise ValueError('cannot widen a wrapped term in concat')
                    coeff <<= child.width
                    if c:
                        if coeff and xs != variables:
                            raise ValueError('concat of incompatible terms')
                        coeff += c
                        variables = xs
            elif op == 'slice' and (not args[0][1] or e.value == 0):
                coeff, variables = args[0][0] >> e.value, args[0][1]
            elif op == 'mux' and not args[0][1]:
                coeff, variables = args[1] if args[0][0] else args[2]
            elif op == 'or' and (args[0][0] == 0 or args[1][0] == 0 or args[0] == args[1]):
                coeff, variables = args[0] if args[0][0] else args[1]
            elif all(not v for _, v in args) and op in ('add', 'or', 'and', 'not'):
                x = args[0][0]
                y = args[-1][0]
                coeff = {'add': x+y, 'or': x|y, 'and': x&y, 'not': ~x}[op]
                variables = ()
            else:
                raise ValueError(f'unsupported {op} at {e.width} bits, controls {left},{right}')
            coeff &= mask
            values.append((coeff, variables if coeff else ()))
        expected_coeff = (1 << (left + right)) % (1 << output.width)
        expected = (expected_coeff, tuple(sorted((a.name, b.name))) if expected_coeff else ())
        if values[-1] != expected:
            raise ValueError(f'coefficient mismatch for controls {left}, {right}: {values[-1]} vs {expected}')
        cases += 1
    return cases
