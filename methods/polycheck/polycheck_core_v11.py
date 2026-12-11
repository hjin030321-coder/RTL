"""Guarded typed concat normalization; historical checker modules stay frozen.

Only an outer factor 2**k at width W authorizes a congruence lift modulo
2**(W-k). The lift is NOT an exact replacement for its inner expression.
Narrower wraps and extension kinds survive. Sign-prefix recognition uses the
actual MSB of a provably identical typed payload, never a net-name guess.
This implementation remains trusted code, not a machine-proved kernel.
"""
import polycheck_v6 as base
import polycheck_core_v10 as previous

Parser = previous.Parser
Unsupported = base.Unsupported
BudgetExceeded = base.BudgetExceeded


class Normalizer(previous.Normalizer):
    def __init__(self, limits, work):
        super().__init__(limits, work)
        self.lift_memo = {}
        self.rules = dict(zero_tail=0, sign_prefix=0, scaled_left_shift=0)

    def make(self, op, width, args=(), data=()):
        self.limits.width(width)
        self.work.add(nodes=1)
        node = base.Node(op, width, tuple(args), tuple(data))
        self.owned.append(node)  # Exact and lift caches use object identities.
        return node

    def resize(self, node, width, signed=False):
        if node.width == width:
            return node
        op = 'trunc' if node.width > width else ('sext' if signed else 'zext')
        return self.make(op, width, (node,))

    def parts(self, node, depth):
        """Flatten only concatenation, without changing bit order or widths."""
        self.limits.depth(depth)
        self.work.add(operations=1)
        if node.op != 'concat':
            return [node]
        if sum(c.width for c in node.args) != node.width or not node.args:
            raise Unsupported('typed concatenation width mismatch')
        result = []
        for child in node.args:
            result.extend(self.parts(child, depth+1))
        return result

    def sign_prefix(self, pieces, depth):
        """Return exact sext for {actual sign copies, payload}, else None."""
        if len(pieces) < 2:
            return None
        payload = pieces[-1]
        payload_form = None
        for prefix in pieces[:-1]:
            self.work.add(operations=1)
            bit = prefix
            if prefix.op == 'repeat':
                if (len(prefix.args) != 1 or prefix.args[0].width != 1
                        or prefix.data[0] != prefix.width):
                    return None
                bit = prefix.args[0]
            if (bit.op != 'slice' or bit.width != 1
                    or bit.data != (payload.width-1, payload.width-1)
                    or bit.args[0].width != payload.width):
                return None
            if payload_form is None:
                payload_form = self.normalize(payload, depth+1)
            if self.normalize(bit.args[0], depth+1) != payload_form:
                return None
        self.rules['sign_prefix'] += 1
        return self.make('sext', sum(p.width for p in pieces), (payload,))

    def lift(self, node, precision, width, depth):
        """Return width-bit L with L == node (mod 2**precision), not exactly.

        precision stays fixed through recursion. In particular a zext of an
        r-bit addition with r < precision must keep that addition's wrap.
        """
        self.limits.depth(depth)
        self.work.add(operations=1)
        if not 1 <= precision <= width or node.width < precision:
            raise Unsupported('invalid low-bit congruence lift')
        key = (id(node), precision, width)
        if key in self.lift_memo:
            return self.lift_memo[key]
        op = node.op
        if op == 'concat':
            signed = self.sign_prefix(self.parts(node, depth+1), depth+1)
            if signed is not None:
                result = self.lift(signed, precision, width, depth+1)
            else:
                result = self.resize(node, width)
        elif op == 'const':
            result = self.make('const', width, data=(node.data[0] & ((1<<width)-1),))
        elif op in ('+', '-', '*', 'unary+', 'unary-'):
            if any(c.width != node.width for c in node.args):
                raise Unsupported('typed ring width mismatch in congruence lift')
            children = [self.lift(c, precision, width, depth+1) for c in node.args]
            result = self.make(op, width, children)
        elif op == 'trunc' and node.args[0].width >= node.width:
            result = self.lift(node.args[0], precision, width, depth+1)
        elif (op == 'slice' and node.data == (node.width-1, 0)
              and node.args[0].width >= node.width):
            result = self.lift(node.args[0], precision, width, depth+1)
        elif op in ('zext', 'sext') and node.args[0].width <= node.width:
            child = node.args[0]
            if child.width >= precision:
                result = self.lift(child, precision, width, depth+1)
            else:
                # Preserve the EXACT narrower child. Do not distribute an
                # extension through its arithmetic or recover discarded bits.
                result = self.resize(child, width, signed=(op == 'sext'))
        else:
            # Right shifts, high slices, bitwise operations and other opaque
            # expressions retain their exact typed semantics and boundaries.
            result = self.resize(node, width)
        self.lift_memo[key] = result
        return result

    def scaled(self, node, amount, width, depth):
        lifted = self.lift(node, width-amount, width, depth+1)
        factor = self.make('const', width, data=(1<<amount,))
        product = self.make('*', width, (lifted, factor))
        return super().normalize(product, depth+1)

    def normalize(self, node, depth=1):
        self.limits.depth(depth)
        key = id(node)
        if key in self.memo:
            return self.memo[key]
        result = None
        if node.op == 'concat':
            pieces = self.parts(node, depth+1)
            amount = 0
            while pieces and pieces[-1].op == 'const' and pieces[-1].data[0] == 0:
                amount += pieces.pop().width
            if amount == node.width:
                result = self.form(node.width, {})
            elif 0 < amount < node.width:
                high = pieces[0] if len(pieces) == 1 else self.make(
                    'concat', node.width-amount, pieces)
                self.rules['zero_tail'] += 1
                result = self.scaled(high, amount, node.width, depth)
            else:
                signed = self.sign_prefix(pieces, depth+1)
                if signed is not None:
                    result = self.normalize(signed, depth+1)
        elif (node.op == 'shl' and node.args[1].op == 'const'
              and node.args[0].width == node.width):
            amount = node.args[1].data[0]
            if 0 <= amount < node.width:
                self.rules['scaled_left_shift'] += 1
                result = self.scaled(node.args[0], amount, node.width, depth)
        if result is None:
            return super().normalize(node, depth)
        self.memo[key] = result
        return result

    def certificate(self):
        result = super().certificate()
        result['schema'] = 'typed-modular-polynomial-v11'
        result['rule'] += ('; zero-tail concat and constant left shift admit a fixed '
            'low-bit congruence lift only under factor 2**k at W=n+k; narrower '
            'arithmetic boundaries are retained; actual same-payload MSB copies '
            'are exact sign extension')
        result['normalization_counts'] = dict(self.rules)
        return result
