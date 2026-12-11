"""V17 isolated two-state logical semantics on the frozen v11 polynomial core.

Added source operators: &&, ||, !, and unary reduction |. Logical operands are
self-determined; every new operation produces one unsigned bit. No comparison,
four-state, or other reduction syntax is admitted. The parser methods below
retain v10's grammar/budgets with explicit tokenizer, precedence, and typed
module selection; historical modules and globals are never changed.
"""
import re

import polycheck_v6 as base
import polycheck_v8 as v8
import polycheck_core_v10 as parser_previous
import polycheck_core_v11 as previous

Unsupported = base.Unsupported
BudgetExceeded = base.BudgetExceeded
LOGICAL = {'logic_and': 2, 'logic_or': 2, 'logic_not': 1, 'reduce_or': 1}
SURFACE = {'&&': 'logic_and', '||': 'logic_or', 'unary!': 'logic_not', 'unary|': 'reduce_or'}
_TOKEN = re.compile(base._TOKEN.pattern.replace('(?P<sym>', r'(?P<sym>&&|\|\||!|'))
_PREC = {'||': 1, '&&': 2, '|': 3, '^': 4, '&': 5, '<<': 6, '>>': 6,
         '>>>': 6, '+': 7, '-': 7, '*': 8}


class Parser(parser_previous.Parser):
    def __init__(self, source, limits):
        self.limits = limits
        if len(source.encode('utf-8')) > limits.file_byte_limit:
            raise BudgetExceeded('file_byte_limit exceeded')
        self.tokens = []
        pos = 0
        while pos < len(source):
            match = _TOKEN.match(source, pos)
            if not match:
                raise Unsupported(f'unsupported token at character {pos}')
            kind, value = match.lastgroup, match.group()
            pos = match.end()
            if kind in ('space', 'line', 'block'):
                continue
            self.tokens.append((kind, value))
            if len(self.tokens) > limits.node_limit * 20:
                raise BudgetExceeded('token budget (20*node_limit) exceeded')
        self.tokens.append(('eof', '<eof>'))
        self.pos, self.ast_count = 0, 0
        self.decls, self.assigns, self.ports = {}, {}, []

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
        return ParsedModule(self.ports, self.decls, self.assigns, self.limits)

    def expression(self, minprec=0, depth=1):
        self.limits.depth(depth)
        if self.at('~') or self.at('-') or self.at('+') or self.at('!') or self.at('|'):
            op = self.pop()[1]
            left = self.node('unary' + op, (self.expression(9, depth+1),))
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
        while self.tokens[self.pos][1] in _PREC and _PREC[self.tokens[self.pos][1]] >= minprec:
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
                right = self.expression(_PREC[op]+1, depth+1)
            left = self.node(op, (left, right))
        if minprec == 0 and self.at('?'):
            self.pop()
            yes = self.expression(0, depth+1)
            self.need(':')
            no = self.expression(0, depth+1)
            left = self.node('mux', (left, yes, no))
        return left


class ParsedModule(base.ParsedModule):
    def natural(self, expr, depth=1):
        if expr.op in SURFACE:
            self.limits.depth(depth)
            if id(expr) in self._natural:
                return self._natural[id(expr)]
            for child in expr.args:
                self.natural(child, depth+1)
            self._natural[id(expr)] = (1, False)
            return 1, False
        return super().natural(expr, depth)

    def lower(self, expr, context_width=None, context_signed=None, depth=1):
        if expr.op in SURFACE:
            self.limits.depth(depth)
            children = tuple(self.lower(child, depth=depth+1) for child in expr.args)
            node = self.make(SURFACE[expr.op], 1, children)
            # The completed boolean result is unsigned even in a wide context.
            # Explicit $signed casts are handled by the enclosing cast node.
            return self.resize(node, max(1, context_width or 0), False)
        return super().lower(expr, context_width, context_signed, depth)

    def evaluate(self, values):
        """Integer bit evaluation, independent of Z3 and polynomial normalization."""
        memo = {}
        def run(node):
            key = id(node)
            if key in memo:
                return memo[key]
            args = [run(a) for a in node.args]
            op, width = node.op, node.width
            if op == 'input':
                result = values[node.data[1]]
                if type(result) is not int:
                    raise ValueError('inputs must be integers')
            elif op == 'logic_and': result = int(bool(args[0]) and bool(args[1]))
            elif op == 'logic_or': result = int(bool(args[0]) or bool(args[1]))
            elif op == 'logic_not': result = int(not args[0])
            elif op == 'reduce_or': result = int(bool(args[0]))
            elif op == 'const': result = node.data[0]
            elif op == '+': result = args[0]+args[1]
            elif op == '-': result = args[0]-args[1]
            elif op == '*': result = args[0]*args[1]
            elif op == '&': result = args[0]&args[1]
            elif op == '|': result = args[0]|args[1]
            elif op == '^': result = args[0]^args[1]
            elif op == 'unary~': result = ~args[0]
            elif op == 'unary-': result = -args[0]
            elif op in ('unary+', 'trunc', 'zext'): result = args[0]
            elif op == 'sext':
                source_width = node.args[0].width
                result = args[0] - (1 << source_width) if args[0] & (1 << (source_width-1)) else args[0]
            elif op == 'mux': result = args[1] if args[0] else args[2]
            elif op == 'shl': result = args[0] << args[1] if args[1] < width else 0
            elif op == 'lshr': result = args[0] >> min(args[1], width)
            elif op == 'ashr':
                signed = args[0] - (1 << width) if args[0] & (1 << (width-1)) else args[0]
                result = signed >> min(args[1], width)
            elif op == 'slice': result = args[0] >> node.data[1]
            elif op == 'concat':
                result = 0
                for value, child in zip(args, node.args):
                    result = (result << child.width) | value
            elif op == 'repeat':
                result = 0
                for _ in range(node.data[0]):
                    result = (result << node.args[0].width) | args[0]
            else: raise Unsupported(f'unknown elaborated node {op}')
            memo[key] = result & ((1 << width)-1)
            return memo[key]
        return {name: run(self.nets[name]) for name in self.ports if self.decls[name].direction == 'output'}


def evaluate(module, values):
    """Replay original typed nodes using integers, independently of the solver."""
    return module.evaluate(values)


def constant_value(node, args):
    if node.op in LOGICAL:
        if node.width != 1 or len(args) != LOGICAL[node.op] or node.data:
            raise Unsupported('malformed typed logical operation')
        if node.op == 'logic_and': return int(bool(args[0]) and bool(args[1]))
        if node.op == 'logic_or': return int(bool(args[0]) or bool(args[1]))
        if node.op == 'logic_not': return int(not args[0])
        return int(bool(args[0]))
    return v8.constant_value(node, args)


class Specializer(v8.Specializer):
    def __init__(self, assignment, limits, work, structural_mux=False):
        super().__init__(assignment, limits, work)
        self.structural_mux = structural_mux

    def visit(self, node, depth=1):
        self.limits.depth(depth)
        key = id(node)
        if key in self.memo:
            return self.memo[key]
        if node.op not in LOGICAL and not (node.op == 'mux' and self.structural_mux):
            return super().visit(node, depth)
        self.work.add(operations=1)
        children = tuple(self.visit(child, depth+1) for child in node.args)
        if all(child.op == 'const' for child in children):
            value = self.make('const', node.width,
                              data=(constant_value(node, [c.data[0] for c in children]),))
        elif node.op == 'mux' and children[0].op == 'const':
            value = children[1] if children[0].data[0] else children[2]
        elif all(a is b for a,b in zip(children,node.args)):
            value = node
        else:
            value = self.make(node.op,node.width,children,node.data)
        self.memo[key] = value
        return value


class Normalizer(previous.Normalizer):
    """Typed congruence plus exact truth-bit and 1-bit OR canonicalization.

    Projection never crosses arithmetic boundaries: a bit of (a+b) remains a
    bit of the completed finite-width sum. Only exact concatenation, slice and
    extension wiring is projected. Boolean operands therefore retain wraps.
    """
    def __init__(self, limits, work):
        super().__init__(limits, work)
        self.truth_memo = {}
        self.boolean_payload_memo = {}
        self.rules.update(logical_truth=0, bit_projection=0, boolean_or=0,
                          structural_mux=0, widened_boolean_bitwise=0)

    def bit(self, node, index, depth=1):
        self.limits.depth(depth)
        self.work.add(operations=1)
        if not 0 <= index < node.width:
            raise Unsupported('bit projection outside typed width')
        if node.width == 1:
            return node
        if node.op == 'const':
            return self.make('const',1,data=((node.data[0] >> index)&1,))
        if node.op == 'slice':
            return self.bit(node.args[0], index+node.data[1], depth+1)
        if node.op in ('zext','sext','trunc'):
            child = node.args[0]
            if index < child.width:
                return self.bit(child,index,depth+1)
            if node.op == 'zext':
                return self.make('const',1,data=(0,))
            if node.op == 'sext':
                return self.bit(child,child.width-1,depth+1)
            raise Unsupported('malformed typed truncation projection')
        if node.op == 'concat':
            remaining = index
            for child in reversed(node.args):
                if remaining < child.width:
                    return self.bit(child,remaining,depth+1)
                remaining -= child.width
            raise Unsupported('typed concatenation width mismatch')
        if node.op == 'repeat':
            return self.bit(node.args[0],index % node.args[0].width,depth+1)
        return self.make('slice',1,(node,),(index,index))

    def truth(self, node, depth=1):
        self.limits.depth(depth)
        if node.width == 1:
            return node
        key = id(node)
        if key in self.truth_memo:
            return self.truth_memo[key]
        pieces = [self.bit(node,i,depth+1) for i in range(node.width)]
        while len(pieces) > 1:
            pieces = [self.make('|',1,pieces[i:i+2]) if i+1 < len(pieces)
                      else pieces[i] for i in range(0,len(pieces),2)]
        self.truth_memo[key] = pieces[0]
        return pieces[0]

    def boolean_payload(self, node, depth):
        """Recognize exact zero-extended one-bit bitwise expressions only."""
        self.limits.depth(depth)
        self.work.add(operations=1)
        key = id(node)
        if key in self.boolean_payload_memo:
            return self.boolean_payload_memo[key]
        result = None
        if node.width == 1:
            result = node
        elif node.op == 'zext' and node.args[0].width == 1:
            result = node.args[0]
        elif node.op == 'const' and node.data[0] in (0,1):
            result = self.make('const',1,data=node.data)
        elif node.op in ('&','|','^') and len(node.args) == 2:
            children = tuple(self.boolean_payload(c,depth+1) for c in node.args)
            if all(c is not None for c in children):
                result = self.make(node.op,1,children)
        self.boolean_payload_memo[key] = result
        return result

    def or_leaves(self, node, depth):
        self.limits.depth(depth)
        self.work.add(operations=1)
        if node.op == '|' and node.width == 1:
            if len(node.args) != 2 or any(c.width != 1 for c in node.args):
                raise Unsupported('malformed one-bit OR')
            return self.or_leaves(node.args[0],depth+1)+self.or_leaves(node.args[1],depth+1)
        return [node]

    def or_forms(self, form, depth):
        """Flatten only an exact one-bit OR atom, never a polynomial sum."""
        self.limits.depth(depth)
        self.work.add(operations=1)
        width, terms = self.forms[form]
        if width == 1 and len(terms) == 1:
            monomial, coefficient = terms[0]
            if coefficient == 1 and len(monomial) == 1:
                op, atom_width, data, children = self.atoms[monomial[0]]
                if op == 'bool_or' and atom_width == 1 and not data:
                    return [leaf for child in children for leaf in self.or_forms(child,depth+1)]
        return [form]

    def normalize(self, node, depth=1):
        self.limits.depth(depth)
        key = id(node)
        if key in self.memo:
            return self.memo[key]
        result = None
        if node.op in LOGICAL:
            if node.width != 1 or len(node.args) != LOGICAL[node.op] or node.data:
                raise Unsupported('malformed typed logical operation')
            children = tuple(self.truth(child,depth+1) for child in node.args)
            mapped = {'logic_and':'&','logic_or':'|','logic_not':'unary~'}
            converted = children[0] if node.op == 'reduce_or' else self.make(mapped[node.op],1,children)
            self.rules['logical_truth'] += 1
            result = self.normalize(converted,depth+1)
        elif node.op == 'slice' and node.width == 1:
            converted = self.bit(node.args[0],node.data[1],depth+1)
            if not (converted.op == 'slice' and converted.args[0] is node.args[0]
                    and converted.data == node.data):
                self.rules['bit_projection'] += 1
                result = self.normalize(converted,depth+1)
        elif node.op in ('&','|','^') and node.width > 1:
            payload = self.boolean_payload(node,depth+1)
            if payload is not None:
                self.rules['widened_boolean_bitwise'] += 1
                result = self.normalize(self.make('zext',node.width,(payload,)),depth+1)
        elif node.op == '|' and node.width == 1:
            children = tuple(sorted(set(form for child in self.or_leaves(node,depth+1)
                for form in self.or_forms(self.normalize(child,depth+1),depth+1))))
            zero = self.form(1,{})
            one = self.form(1,{():1})
            children = tuple(c for c in children if c != zero)
            if one in children:
                result = one
            elif not children:
                result = zero
            elif len(children) == 1:
                result = children[0]
            else:
                atom = ('bool_or',1,(),children)
                if atom not in self.atom_ids:
                    self.atom_ids[atom] = len(self.atoms)
                    self.atoms.append(atom)
                    self.budget()
                result = self.form(1,{(self.atom_ids[atom],):1})
            self.rules['boolean_or'] += 1
        elif node.op == 'mux':
            self.rules['structural_mux'] += 1
            if node.args[0].width != 1:
                converted = self.make('mux',node.width,
                    (self.truth(node.args[0],depth+1),*node.args[1:]))
                result = self.normalize(converted,depth+1)
        if result is None:
            return super().normalize(node,depth)
        self.memo[key] = result
        return result

    def certificate(self):
        result = super().certificate()
        result['schema'] = 'typed-modular-polynomial-v17'
        result['rule'] += ('; logical truth is nonzero at self-determined operand widths; '
            'logical/reduction results are one unsigned bit; exact wiring bit projections '
            'and associative commutative idempotent one-bit OR preserve truth; bitwise '
            'operations on zero-extended one-bit values commute with that zero extension; typed MUX '
            'structural congruence requires equal condition and both equal branches')
        return result
