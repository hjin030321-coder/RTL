"""Bounded word-IR rewrite for unsigned products of variable left shifts."""
from word_ir_v5 import Expr, Output, Program


def extend(x, width):
    if x.width == width:
        return x
    return Expr('zext', width, (x,))


def field(x, low, width):
    return Expr('slice', width, (x,), value=low)


def shl(x, k):
    return Expr('shl', x.width, (x, k))


def const(value):
    return Expr('const', max(1, value.bit_length()), value=value)


def sum_counts(m, n):
    width = max(m.width, n.width) + 1
    return Expr('add', width, (extend(m, width), extend(n, width)))


def decode(group, value):
    """Shared one-hot code for a 1- or 2-bit slice."""
    bits = [field(group, i, 1) for i in range(group.width)]
    terms = [b if (value >> i) & 1 else Expr('not', 1, (b,)) for i, b in enumerate(bits)]
    return terms[0] if len(terms) == 1 else Expr('and', 1, tuple(terms))


def stages(product, amount, group_size, reverse):
    starts = list(range(0, amount.width, group_size))
    if reverse:
        starts.reverse()
    node = product
    for base in starts:
        group = field(amount, base, min(group_size, amount.width - base))
        if group.width == 1:
            node = Expr('mux', node.width, (group, shl(node, const(1 << base)), node))
            continue
        zero = Expr('const', node.width, value=0)
        terms = []
        for digit in range(1 << group.width):
            shifted = shl(node, const(digit << base)) if digit else node
            terms.append(Expr('mux', node.width, (decode(group, digit), shifted, zero)))
        left = Expr('or', node.width, tuple(terms[:2]))
        right = Expr('or', node.width, tuple(terms[2:]))
        node = Expr('or', node.width, (left, right))
    return node


def shift_networks(product, m, n):
    amount = sum_counts(m, n)
    split = min(2, m.width - 1)
    low = sum_counts(field(m, 0, split), field(n, 0, split))
    high = sum_counts(field(m, split, m.width - split), field(n, split, n.width - split))
    scaled = Expr('concat', high.width + split, (high, Expr('const', split, value=0)))
    return {
        'sum': shl(product, amount),
        'binary_high': stages(product, amount, 1, True),
        'radix4_low': stages(product, amount, 2, False),
        'radix4_high': stages(product, amount, 2, True),
        'split_counts': shl(shl(product, low), scaled),
    }


def shifted_operand(e, width):
    if e.op == 'zext':
        e = e.args[0]
    if e.op != 'shl':
        return None
    x, count = e.args
    if x.op == 'zext':
        x = x.args[0]
    if count.op != 'input' or not 2 <= count.width <= 8:
        return None
    # A narrow shift followed by zero extension must preserve EVERY input bit.
    if e.width != width and x.width + (1 << count.width) - 1 > e.width:
        return None
    return x, count


def candidates(program):
    program.validate()
    if len(program.outputs) != 1:
        return {}
    output, = program.outputs
    root = output.expr
    if root.op != 'mul':
        return {}
    left, right = (shifted_operand(x, root.width) for x in root.args)
    if left is None or right is None:
        return {}
    a, m = left
    b, n = right
    if m.width != n.width:
        return {}
    width = min(root.width, a.width + b.width)
    product = extend(Expr('mul', width, (extend(a, width), extend(b, width))), root.width)
    return {name: Program(program.inputs, (Output(output.name, value, output.signed),))
            for name, value in shift_networks(product, m, n).items()}
