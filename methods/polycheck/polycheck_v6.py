"""Independent, fail-closed checker for a restricted combinational Verilog subset.

The proof domain is two-state, fixed-width bit vectors. A wire assignment is a
real sizing boundary. Only +, -, unary minus and * are polynomial operations in
Z/(2**width); other operations are typed congruence atoms containing normalized
children. Different normal forms mean NOT ESTABLISHED, never a counterexample.
No v5 IR, frontend, rewrite engine, simulator, or random samples are trusted.

Accepted: one module, ANSI/non-ANSI ordered ports, descending [N:0] declarations,
wire nets, whole-net continuous assignments, fully sized 2-state literals,
$unsigned/$signed, + - * & | ^ ~, ?:, << >> >>>, concatenation, replication,
and constant bit/part selects on nets. Unsupported syntax fails closed.
No parameters, preprocessing, delays, strengths, four-state values, implicit
nets, procedural code, dynamic/ascending selects or behavioral cells.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path


class Unsupported(ValueError):
    pass


class BudgetExceeded(ValueError):
    pass


@dataclass(frozen=True)
class Limits:
    term_limit: int = 10000
    degree_limit: int = 64
    node_limit: int = 100000
    width_limit: int = 4096
    depth_limit: int = 128
    file_byte_limit: int = 2 * 1024 * 1024
    operation_limit: int = 1000000

    def __post_init__(self):
        for name, value in vars(self).items():
            if type(value) is not int or value < 1:
                raise BudgetExceeded(f'{name} must be a positive integer')

    def width(self, width):
        if width < 1:
            raise Unsupported('zero or negative width')
        if width > self.width_limit:
            raise BudgetExceeded('width_limit exceeded')
        return width

    def depth(self, depth):
        if depth > self.depth_limit:
            raise BudgetExceeded('depth_limit exceeded')


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple = ()
    data: tuple = ()


@dataclass(frozen=True)
class Decl:
    name: str
    direction: str
    width: int
    signed: bool

    def record(self):
        return dict(name=self.name, width=self.width, signed=self.signed)


@dataclass(frozen=True)
class Node:
    op: str
    width: int
    args: tuple = ()
    data: tuple = ()


# Escaped identifiers are consumed BEFORE punctuation/comments; their terminating
# whitespace is mandatory and their interior is never interpreted as syntax.
_TOKEN = re.compile(r"(?P<space>\s+)|(?P<escape>\\[^\s]+(?=\s))|(?P<line>//[^\n]*)|"
                    r"(?P<block>/\*[\s\S]*?\*/)|"
                    r"(?P<const>[0-9][0-9_]*'[sS]?[bBoOdDhH][0-9a-fA-F_xXzZ?]+)|"
                    r"(?P<id>[A-Za-z_$][A-Za-z0-9_$]*)|(?P<int>[0-9][0-9_]*)|"
                    r"(?P<sym>>>>|<<|>>|[()\[\]{},;:=?+*\-~&|^])")
# Reject Verilog/SystemVerilog reserved words as bare identifiers, even when
# the statement using them otherwise fits this deliberately smaller grammar.
_KEYWORDS = set("""
accept_on alias always always_comb always_ff always_latch and assert assign assume
automatic before begin bind bins binsof bit break buf bufif0 bufif1 byte case
casex casez cell chandle checker class clocking cmos config const constraint
context continue cover covergroup coverpoint cross deassign default defparam
design disable dist do edge else end endcase endchecker endclass endclocking
endconfig endfunction endgenerate endgroup endinterface endmodule endpackage
endprimitive endprogram endproperty endspecify endsequence endtable endtask enum
event eventually expect export extends extern final first_match for force
foreach forever fork forkjoin function generate genvar global highz0 highz1 if
iff ifnone ignore_bins illegal_bins implements implies import incdir include
initial inout input inside instance int integer interconnect interface intersect
join join_any join_none large let liblist library local localparam logic longint
macromodule matches medium modport module nand negedge nettype new nexttime nmos
nor noshowcancelled not notif0 notif1 null or output package packed parameter
pmos posedge primitive priority program property protected pull0 pull1 pulldown
pullup pulsestyle_ondetect pulsestyle_onevent pure rand randc randcase randsequence
rcmos real realtime ref reg reject_on release repeat restrict return rnmos rpmos
rtran rtranif0 rtranif1 s_always s_eventually s_nexttime s_until s_until_with
scalared sequence shortint shortreal showcancelled signed small soft solve specify
specparam static string strong strong0 strong1 struct super supply0 supply1
sync_accept_on sync_reject_on table tagged task this throughout time timeprecision
timeunit tran tranif0 tranif1 tri tri0 tri1 triand trior trireg type typedef union
unique unique0 unsigned until until_with untyped use uwire var vectored virtual
void wait wait_order wand weak weak0 weak1 while wildcard wire with within wor
xnor xor
""".split())
_PREC = {'|': 1, '^': 2, '&': 3, '<<': 4, '>>': 4, '>>>': 4, '+': 5, '-': 5, '*': 6}


class Parser:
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

    def at(self, text):
        return self.tokens[self.pos][1] == text

    def pop(self):
        token = self.tokens[self.pos]
        self.pos += 1
        return token

    def need(self, text):
        if not self.at(text):
            raise Unsupported(f'expected {text!r}, got {self.tokens[self.pos][1]!r}')
        self.pop()

    def ident(self):
        kind, text = self.pop()
        if kind == 'escape':
            return text[1:]
        if kind != 'id' or text in _KEYWORDS or text.startswith('$'):
            raise Unsupported(f'expected identifier, got {text!r}')
        return text

    def integer(self):
        kind, text = self.pop()
        if kind != 'int' or len(text) > 16:
            raise Unsupported('expected a small nonnegative decimal index/count')
        return int(text.replace('_', ''))

    def spec(self, direction):
        if direction != 'wire' and self.at('wire'):
            self.pop()
        signed = False
        if self.at('signed') or self.at('unsigned'):
            signed = self.pop()[1] == 'signed'
        width = 1
        if self.at('['):
            self.pop()
            high = self.integer()
            self.need(':')
            low = self.integer()
            self.need(']')
            if low != 0 or high < low:
                raise Unsupported('only descending zero-based declarations are supported')
            width = self.limits.width(high + 1)
        return direction, width, signed

    def declare(self, name, spec):
        if name in self.decls:
            raise Unsupported(f'duplicate declaration: {name}')
        self.decls[name] = Decl(name, *spec)
        if len(self.decls) > self.limits.node_limit:
            raise BudgetExceeded('node_limit exceeded by declarations')

    def node(self, op, args=(), data=()):
        self.ast_count += 1
        if self.ast_count > self.limits.node_limit:
            raise BudgetExceeded('node_limit exceeded by expressions')
        return Expr(op, tuple(args), tuple(data))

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
                    self.declare(self.ident(), spec)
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
                if name in self.assigns:
                    raise Unsupported(f'multiple drivers: {name}')
                self.assigns[name] = rhs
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
            base, payload = value[0].lower(), value[1:]
            if any(c in payload.lower() for c in 'xz?'):
                raise Unsupported('four-state literal is unsupported')
            try:
                number = int(payload, {'b': 2, 'o': 8, 'd': 10, 'h': 16}[base])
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
            right = self.expression(_PREC[op]+1, depth+1)
            left = self.node(op, (left, right))
        if minprec == 0 and self.at('?'):
            self.pop()
            yes = self.expression(0, depth+1)
            self.need(':')
            no = self.expression(0, depth+1)
            left = self.node('mux', (left, yes, no))
        return left


@dataclass
class ParsedModule:
    ports: list
    decls: dict
    assigns: dict
    limits: Limits
    nets: dict = field(default_factory=dict)
    _natural: dict = field(default_factory=dict)
    _active: set = field(default_factory=set)
    _node_count: int = 0
    _port_indexes: dict = field(default_factory=dict)

    def __post_init__(self):
        self._port_indexes = {name: i for i, name in enumerate(self.ports)}
        for name in self.decls:
            self.resolve(name, 1)

    @property
    def interface(self):
        return {direction + 's': [self.decls[n].record() for n in self.ports
                                 if self.decls[n].direction == direction]
                for direction in ('input', 'output')}

    @property
    def ordered_interface(self):
        return [dict(direction=self.decls[n].direction, **self.decls[n].record()) for n in self.ports]

    def make(self, op, width, args=(), data=()):
        self.limits.width(width)
        self._node_count += 1
        if self._node_count > self.limits.node_limit:
            raise BudgetExceeded('node_limit exceeded during sizing')
        return Node(op, width, tuple(args), tuple(data))

    def resize(self, node, width, signed):
        if node.width == width:
            return node
        return self.make('trunc' if width < node.width else ('sext' if signed else 'zext'), width, (node,))

    def natural(self, expr, depth=1):
        self.limits.depth(depth)
        # Identity keys avoid recursive dataclass hashing before depth checks.
        key = id(expr)
        if key in self._natural:
            return self._natural[key]
        op = expr.op
        if op == 'ref':
            name = expr.data[0]
            if name not in self.decls:
                raise Unsupported(f'undeclared reference: {name}')
            d = self.decls[name]
            result = d.width, d.signed
        elif op == 'const':
            result = expr.data[:2]
        else:
            types = [self.natural(a, depth+1) for a in expr.args]
            if op in ('signed', 'unsigned'):
                result = types[0][0], op == 'signed'
            elif op == 'slice':
                high, low = expr.data
                if high >= types[0][0]:
                    raise Unsupported('select is outside its declared net')
                result = high-low+1, False
            elif op == 'concat':
                result = sum(t[0] for t in types), False
            elif op == 'repeat':
                result = types[0][0] * expr.data[0], False
            elif op in ('<<', '>>', '>>>', 'unary+', 'unary-', 'unary~'):
                result = types[0]
            elif op == 'mux':
                result = max(types[1][0], types[2][0]), types[1][1] and types[2][1]
            else:
                result = max(t[0] for t in types), all(t[1] for t in types)
        self.limits.width(result[0])
        self._natural[key] = result
        return result

    def resolve(self, name, depth):
        self.limits.depth(depth)
        if name in self.nets:
            return self.nets[name]
        if name in self._active:
            raise Unsupported(f'combinational cycle at {name}')
        if name not in self.decls:
            raise Unsupported(f'undeclared reference: {name}')
        self._active.add(name)
        decl = self.decls[name]
        if decl.direction == 'input':
            node = self.make('input', decl.width, data=(self._port_indexes[name], name))
        else:
            expr = self.assigns[name]
            _, signed = self.natural(expr)
            node = self.lower(expr, decl.width, None, depth+1)
            node = self.resize(node, decl.width, signed)
        self.nets[name] = node
        self._active.remove(name)
        return node

    def lower(self, expr, context_width=None, context_signed=None, depth=1):
        self.limits.depth(depth)
        natural_width, natural_signed = self.natural(expr, depth)
        width = max(natural_width, context_width or 0)
        signed = natural_signed if context_signed is None else context_signed
        self.limits.width(width)
        op = expr.op
        if op == 'ref':
            return self.resize(self.resolve(expr.data[0], depth+1), width, signed)
        if op == 'const':
            return self.resize(self.make('const', natural_width, data=(expr.data[2],)), width, signed)
        # These expressions are self-determined: enclosing width/sign cannot
        # alter their children. Only their completed bit pattern is extended.
        if op in ('signed', 'unsigned', 'concat', 'repeat', 'slice'):
            children = tuple(self.lower(a, depth=depth+1) for a in expr.args)
            if op in ('signed', 'unsigned'):
                node = children[0]
            else:
                node = self.make(op, natural_width, children, expr.data)
            return self.resize(node, width, signed)
        if op == 'mux':
            children = (self.lower(expr.args[0], depth=depth+1),
                        self.lower(expr.args[1], width, signed, depth+1),
                        self.lower(expr.args[2], width, signed, depth+1))
        elif op in ('<<', '>>', '>>>'):
            children = (self.lower(expr.args[0], width, signed, depth+1),
                        self.lower(expr.args[1], depth=depth+1))
            op = {'<<': 'shl', '>>': 'lshr', '>>>': 'ashr' if signed else 'lshr'}[op]
        else:
            children = tuple(self.lower(a, width, signed, depth+1) for a in expr.args)
        return self.make(op, width, children)

    def evaluate(self, values):
        """Deterministic bit evaluation for testing; never used by check_files."""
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


def parse_verilog(source, **options):
    try:
        return Parser(source, Limits(**options)).parse()
    except RecursionError as error:
        raise BudgetExceeded('Python recursion limit reached') from error


class Normalizer:
    def __init__(self, limits):
        self.limits = limits
        self.forms, self.form_ids = [], {}
        self.atoms, self.atom_ids = [], {}
        self.memo, self.operations = {}, 0

    def budget(self):
        if len(self.forms) + len(self.atoms) > self.limits.node_limit:
            raise BudgetExceeded('node_limit exceeded during normalization')
        if self.operations > self.limits.operation_limit:
            raise BudgetExceeded('operation_limit exceeded during normalization')

    def form(self, width, terms):
        self.operations += len(terms)
        self.budget()
        modulus = 1 << width
        canonical = tuple(sorted((monomial, coefficient % modulus) for monomial, coefficient in terms.items()
                                 if coefficient % modulus))
        if len(canonical) > self.limits.term_limit:
            raise BudgetExceeded('term_limit exceeded')
        if any(len(monomial) > self.limits.degree_limit for monomial, _ in canonical):
            raise BudgetExceeded('degree_limit exceeded')
        key = (width, canonical)
        if key not in self.form_ids:
            self.form_ids[key] = len(self.forms)
            self.forms.append(key)
            self.budget()
        return self.form_ids[key]

    def normalize(self, node, depth=1):
        self.limits.depth(depth)
        key = id(node)
        if key in self.memo:
            return self.memo[key]
        children = tuple(self.normalize(a, depth+1) for a in node.args)
        op, width = node.op, node.width
        if op == 'const':
            result = self.form(width, {(): node.data[0]})
        elif op in ('+', '-', '*', 'unary+', 'unary-'):
            self.operations += sum(len(self.forms[c][1]) for c in children)
            self.budget()
            polys = [dict(self.forms[c][1]) for c in children]
            if any(self.forms[c][0] != width for c in children):
                raise Unsupported('internal width mismatch in ring operation')
            if op == 'unary+':
                result = children[0]
            elif op == 'unary-':
                result = self.form(width, {m: -c for m,c in polys[0].items()})
            elif op in ('+', '-'):
                terms = dict(polys[0])
                for m,c in polys[1].items():
                    self.operations += 1
                    terms[m] = terms.get(m, 0) + (c if op == '+' else -c)
                result = self.form(width, terms)
            else:
                self.operations += len(polys[0])*len(polys[1])
                self.budget()
                terms = {}
                modulus = 1 << width
                for ma,ca in polys[0].items():
                    for mb,cb in polys[1].items():
                        monomial = tuple(sorted(ma+mb))
                        if len(monomial) > self.limits.degree_limit:
                            raise BudgetExceeded('degree_limit exceeded')
                        value = (terms.get(monomial, 0)+ca*cb) % modulus
                        if value:
                            terms[monomial] = value
                        else:
                            terms.pop(monomial, None)
                        if len(terms) > self.limits.term_limit:
                            raise BudgetExceeded('term_limit exceeded')
                result = self.form(width, terms)
        else:
            # Atom identity uses exact structural tuples in one shared intern
            # table, never a wire name, digest collision, or fresh variable.
            atom_key = (op, width, node.data, children)
            if atom_key not in self.atom_ids:
                self.atom_ids[atom_key] = len(self.atoms)
                self.atoms.append(atom_key)
                self.budget()
            result = self.form(width, {(self.atom_ids[atom_key],): 1})
        self.budget()
        self.memo[key] = result
        return result

    def certificate(self):
        return dict(schema='typed-modular-polynomial-v6', semantics='two-state-bit-vectors',
                    rule='equal exact canonical polynomials modulo 2**width with typed congruence atoms',
                    normal_forms=[dict(id=i, width=w, terms=[dict(coefficient=c, monomial=list(m)) for m,c in ts])
                                  for i,(w,ts) in enumerate(self.forms)],
                    atoms=[dict(id=i, op=op, width=w, data=list(data), children=list(children))
                           for i,(op,w,data,children) in enumerate(self.atoms)])


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def check_files(left: Path, right: Path, **options):
    """Prove identical ordered interfaces and normalized outputs, or fail closed."""
    started = time.monotonic()
    checker_path = Path(__file__).resolve()
    result = dict(schema='polycheck-v6', status='unsupported', reason='not checked',
                  reference=dict(path=str(Path(left).resolve())),
                  candidate=dict(path=str(Path(right).resolve())),
                  checker=dict(path=str(checker_path), sha256=_digest(checker_path.read_bytes())),
                  budgets=options, outputs=[])
    result['checker_sha256'] = result['checker']['sha256']
    try:
        limits = Limits(**options)
        result['budgets'] = vars(limits)
        modules, sources = [], []
        endpoints = (('reference', Path(left), 'left'), ('candidate', Path(right), 'right'))
        for endpoint, path, alias in endpoints:
            with path.open('rb') as stream:
                data = stream.read(limits.file_byte_limit + 1)
            if len(data) > limits.file_byte_limit:
                raise BudgetExceeded('file_byte_limit exceeded')
            result[endpoint]['sha256'] = _digest(data)
            sources.append(data)
        for (endpoint, path, alias), data in zip(endpoints, sources):
            module = Parser(data.decode('utf-8'), limits).parse()
            modules.append(module)
            result[alias] = dict(result[endpoint], interface=module.ordered_interface)
        lhs, rhs = modules
        result['interface'] = lhs.interface
        result['ordered_interface'] = lhs.ordered_interface
        if lhs.ordered_interface != rhs.ordered_interface:
            result.update(status='not_established', reason='ordered interface mismatch')
        else:
            normalizer = Normalizer(limits)
            for port in lhs.interface['outputs']:
                name = port['name']
                left_form = normalizer.normalize(lhs.nets[name])
                right_form = normalizer.normalize(rhs.nets[name])
                result['outputs'].append(dict(name=name, width=port['width'],
                                              left_normal_form=left_form, right_normal_form=right_form,
                                              equal=left_form == right_form))
            result['certificate'] = normalizer.certificate()
            result['certificate']['outputs'] = result['outputs']
            proved = bool(result['outputs']) and all(o['equal'] for o in result['outputs'])
            result.update(status='proved' if proved else 'not_established',
                          reason='all output normal forms are identical' if proved else
                                 'normal forms differ or no outputs; equivalence not established')
    except (BudgetExceeded, RecursionError) as error:
        result.update(status='budget_exceeded', reason=str(error))
    except (Unsupported, OSError, UnicodeError, ValueError, TypeError) as error:
        result.update(status='unsupported', reason=str(error))
    result['seconds'] = time.monotonic()-started
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--left', required=True, type=Path)
    parser.add_argument('--right', required=True, type=Path)
    parser.add_argument('--out', type=Path)
    for name, default in vars(Limits()).items():
        parser.add_argument('--'+name.replace('_','-'), type=int, default=default)
    args = vars(parser.parse_args())
    left, right, out = args.pop('left'), args.pop('right'), args.pop('out')
    if out:
        out.parent.mkdir(parents=True, exist_ok=True)
        try:
            # Exclusive creation preserves previous evidence, including broken
            # symlinks. A killed checker leaves an explicit non-success state.
            with out.open('x') as stream:
                stream.write(json.dumps(dict(schema='polycheck-v6', status='running',
                                             reference=str(left), candidate=str(right)))+'\n')
        except FileExistsError:
            parser.error(f'refusing to overwrite existing evidence: {out}')
    result = check_files(left, right, **args)
    text = json.dumps(result, indent=2, sort_keys=True)+'\n'
    if out:
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(mode='w', dir=out.parent,
                                             prefix=out.name+'.', suffix='.tmp', delete=False) as stream:
                temporary = Path(stream.name)
                stream.write(text)
            temporary.replace(out)
        finally:
            if temporary is not None and temporary.exists():
                temporary.unlink()
    else:
        print(text, end='')
    return 0 if result['status'] == 'proved' else 1


if __name__ == '__main__':
    raise SystemExit(main())
