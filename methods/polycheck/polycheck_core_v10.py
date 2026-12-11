"""Version-isolated narrow extension to the frozen v6/v8 proof frontend.

A wire declaration assignment is a continuously evaluated net driver, with the
same real width/sign boundary as an explicit assign. Variable initialization,
port defaults and procedural code remain unsupported. Only bare nonnegative
32-bit-range decimal shift counts are accepted as unsized expression integers.

The only new normalization is a guarded bit projection: truncating a right
shift selects original source bits if ALL selected bits lie within the source.
No wraparound, extension, truncation boundary or sign-fill bits are discarded.
This parser and normalizer are trusted code, not a machine-proved proof kernel.
"""
import polycheck_v6 as base
import polycheck_v8 as v8

Unsupported = base.Unsupported
BudgetExceeded = base.BudgetExceeded


class Parser(base.Parser):
    # These two methods retain the frozen grammar/validation, with only the
    # declaration-driver and restricted shift-count cases added explicitly.
    def driver(self, name, rhs):
        if name in self.assigns:
            raise Unsupported(f'multiple drivers: {name}')
        self.assigns[name] = rhs

    def parse(self):
        self.need('module')
        self.ident()  # Module names do not affect pin semantics.
        self.need('(')
        ansi = self.at('input') or self.at('output')
        spec = None
        if not self.at(')'):
            while True:
                if ansi:
                    if self.at('input') or self.at('output'):
                        spec = self.spec(self.pop()[1])
                    if spec is None:
                        raise Unsupported('missing ANSI port declaration')
                    name = self.ident()
                    self.declare(name, spec)
                else:
                    name = self.ident()
                self.ports.append(name)
                if self.at(')'):
                    break
                self.need(',')
        self.need(')')
        self.need(';')
        if len(set(self.ports)) != len(self.ports):
            raise Unsupported('duplicate header port')
        while not self.at('endmodule'):
            if self.at('wire') or self.at('input') or self.at('output'):
                direction = self.pop()[1]
                if ansi and direction != 'wire':
                    raise Unsupported('ANSI port redeclaration')
                spec = self.spec(direction)
                while True:
                    name = self.ident()
                    self.declare(name, spec)
                    if self.at('='):
                        if direction != 'wire':
                            raise Unsupported('only wire net declaration assignments are supported')
                        self.pop()
                        self.driver(name, self.expression())
                    if self.at(';'):
                        break
                    self.need(',')
                self.need(';')
            elif self.at('assign'):
                self.pop()
                name = self.ident()
                self.need('=')
                rhs = self.expression()
                self.need(';')
                self.driver(name, rhs)
            else:
                raise Unsupported(f'unsupported module statement {self.tokens[self.pos][1]!r}')
        self.pop()
        self.need('<eof>')
        if not self.ports:
            raise Unsupported('empty interface')
        expected = {name for name, d in self.decls.items() if d.direction in ('input', 'output')}
        if set(self.ports) != expected:
            raise Unsupported('header/declaration port mismatch')
        for name in self.assigns:
            if name not in self.decls or self.decls[name].direction == 'input':
                raise Unsupported(f'assign to undeclared net or input: {name}')
        # Validate all nets, including otherwise dead code. A dead cycle or
        # undriven net must not hide malformed input from the checker.
        for name, decl in self.decls.items():
            if decl.direction != 'input' and name not in self.assigns:
                raise Unsupported(f'undriven net: {name}')
        return base.ParsedModule(self.ports, self.decls, self.assigns, self.limits)

    def expression(self, minprec=0, depth=1):
        self.limits.depth(depth)
        if self.at('~') or self.at('-') or self.at('+'):
            op = self.pop()[1]
            left = self.node('unary' + op, (self.expression(7, depth+1),))
        elif self.at('('):
            self.pop()
            left = self.expression(0, depth+1)
            self.need(')')
        elif self.at('{'):
            self.pop()
            if self.tokens[self.pos][0] == 'int':
                count = self.integer()
                if count < 1:
                    raise Unsupported('zero replication unsupported')
                self.limits.width(count)
                self.need('{')
                elements = [self.expression(0, depth+1)]
                while self.at(','):
                    self.pop()
                    elements.append(self.expression(0, depth+1))
                self.need('}')
                self.need('}')
                inner = elements[0] if len(elements) == 1 else self.node('concat', elements)
                left = self.node('repeat', (inner,), (count,))
            else:
                elements = [self.expression(0, depth+1)]
                while self.at(','):
                    self.pop()
                    elements.append(self.expression(0, depth+1))
                self.need('}')
                left = self.node('concat', elements)
        elif self.at('$unsigned') or self.at('$signed'):
            cast = self.pop()[1][1:]
            self.need('(')
            left = self.node(cast, (self.expression(0, depth+1),))
            self.need(')')
        elif self.tokens[self.pos][0] == 'const':
            token = self.pop()[1].replace('_', '')
            digits, value = token.split("'")
            if len(digits) > 16:
                raise BudgetExceeded('literal width exceeds width_limit')
            width = self.limits.width(int(digits))
            signed = value[0].lower() == 's'
            if signed:
                value = value[1:]
            radix, payload = value[0].lower(), value[1:]
            if any(c in payload.lower() for c in 'xz?'):
                raise Unsupported('four-state literal is unsupported')
            try:
                number = int(payload, {'b': 2, 'o': 8, 'd': 10, 'h': 16}[radix])
            except ValueError as error:
                raise Unsupported('invalid sized literal') from error
            left = self.node('const', data=(width, signed, number & ((1 << width)-1)))
        else:
            left = self.node('ref', data=(self.ident(),))
        if self.at('['):
            if left.op != 'ref':
                raise Unsupported('selects are supported only on named nets')
            self.pop()
            high = self.integer()
            low = high
            if self.at(':'):
                self.pop()
                low = self.integer()
            self.need(']')
            if high < low:
                raise Unsupported('ascending part select unsupported')
            left = self.node('slice', (left,), (high, low))
        while self.tokens[self.pos][1] in base._PREC and base._PREC[self.tokens[self.pos][1]] >= minprec:
            op = self.pop()[1]
            if op in ('<<', '>>', '>>>') and self.tokens[self.pos][0] == 'int':
                # This deliberately accepts only a bare positive-range 32-bit
                # decimal shift count, never an unsized arithmetic expression.
                # A following operator must not silently change precedence.
                amount = self.integer()
                if amount > (1 << 31)-1:
                    raise Unsupported('unsized shift amount exceeds signed 32-bit range')
                if self.tokens[self.pos][1] not in (')', '}', ',', ';', ':', '?'):
                    raise Unsupported('unsized shift count must be a bare decimal')
                right = self.node('const', data=(self.limits.width(32), True, amount))
            else:
                right = self.expression(base._PREC[op]+1, depth+1)
            left = self.node(op, (left, right))
        if minprec == 0 and self.at('?'):
            self.pop()
            yes = self.expression(0, depth+1)
            self.need(':')
            no = self.expression(0, depth+1)
            left = self.node('mux', (left, yes, no))
        return left


class Normalizer(v8.Normalizer):
    def normalize(self, node, depth=1):
        self.limits.depth(depth)
        key = id(node)
        if key in self.memo:
            return self.memo[key]
        if node.op == 'trunc':
            shifted = node.args[0]
            if shifted.op in ('lshr', 'ashr') and shifted.args[1].op == 'const':
                source, count = shifted.args
                amount = count.data[0]
                if (source.width == shifted.width and node.width < source.width
                        and 0 <= amount and amount + node.width <= source.width):
                    # Shifted result bits [node.width-1:0] are source bits
                    # [amount+node.width-1:amount], independently of sign fill.
                    sliced = base.Node('slice', node.width, (source,),
                                       (amount + node.width - 1, amount))
                    self.owned.append(sliced)
                    self.work.add(nodes=1)
                    result = super().normalize(sliced, depth)
                    self.memo[key] = result
                    return result
        return super().normalize(node, depth)

    def certificate(self):
        result = super().certificate()
        result['schema'] = 'typed-modular-polynomial-v10'
        result['rule'] += ('; truncation of a constant right shift is a slice only '
                           'when all selected bits lie inside the original typed source')
        return result
