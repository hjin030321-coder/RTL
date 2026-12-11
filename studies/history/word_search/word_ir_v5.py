"""Immutable, explicitly sized bit-vector IR for the v5 RTL experiment.

Port signedness is interface metadata. Arithmetic wraps at *every* expression;
only ``sext`` and ``ashr`` interpret their source as a signed bit-vector.
"""
from dataclasses import dataclass
from pathlib import Path


def _identifier(name):
    if not isinstance(name, str) or not name or any(ord(c) < 33 or ord(c) > 126 or c == '\\' for c in name):
        raise ValueError('identifier must be a nonempty printable token without whitespace or backslash')
    # Always escape: Verilog keywords and punctuation are safe inside a token.
    return '\\' + name + ' '


def _width(width):
    if type(width) is not int or width < 1:
        raise ValueError('bit-vector width must be a positive integer')


@dataclass(frozen=True)
class Port:
    name: str
    width: int
    signed: bool = False


@dataclass(frozen=True)
class Expr:
    op: str
    width: int
    args: tuple = ()
    value: int | None = None
    name: str | None = None


@dataclass(frozen=True)
class Output:
    name: str
    expr: Expr
    signed: bool = False

    @property
    def width(self):
        return self.expr.width


@dataclass(frozen=True)
class Program:
    inputs: tuple[Port, ...]
    outputs: tuple[Output, ...]

    def validate(self):
        if not isinstance(self.inputs, tuple) or not isinstance(self.outputs, tuple):
            raise ValueError('program interfaces must be tuples')
        names = []
        for port in self.inputs + self.outputs:
            _identifier(port.name)
            _width(port.width)
            if type(port.signed) is not bool:
                raise ValueError('signed interface metadata must be boolean')
            names.append(port.name)
        if len(names) != len(set(names)):
            raise ValueError('duplicate input/output identifiers')
        ports = {p.name: p for p in self.inputs}
        done, active = set(), set()

        def visit(e):
            if not isinstance(e, Expr) or not isinstance(e.args, tuple):
                raise ValueError('expressions require Expr objects and tuple arguments')
            if id(e) in active:
                raise ValueError('cyclic expression')
            if id(e) in done:
                return
            _width(e.width)
            active.add(id(e))
            for a in e.args:
                visit(a)
            n = len(e.args)
            if e.op not in ('input',) and e.name is not None:
                raise ValueError('only inputs carry names')
            if e.op not in ('const', 'slice') and e.value is not None:
                raise ValueError('only constants and slices carry a value')
            if e.op == 'input':
                if n or e.name not in ports or ports[e.name].width != e.width:
                    raise ValueError('input expression does not match declared port width/name')
            elif e.op == 'const':
                if n or type(e.value) is not int or not 0 <= e.value < (1 << e.width):
                    raise ValueError('constant is outside its unsigned bit-vector range')
            elif e.op in ('add', 'sub', 'mul', 'and', 'or', 'xor'):
                if n != 2 or any(a.width != e.width for a in e.args):
                    raise ValueError('binary operation requires equal operand/result width')
            elif e.op == 'not':
                if n != 1 or e.args[0].width != e.width:
                    raise ValueError('not requires equal operand/result width')
            elif e.op == 'mux':
                if n != 3 or e.args[0].width != 1 or any(a.width != e.width for a in e.args[1:]):
                    raise ValueError('mux requires one selector bit and equal arm/result widths')
            elif e.op in ('shl', 'lshr', 'ashr'):
                if n != 2 or e.args[0].width != e.width:
                    raise ValueError('shift requires equal left operand/result width')
            elif e.op == 'slice':
                if (n != 1 or type(e.value) is not int or e.value < 0
                        or e.value + e.width > e.args[0].width):
                    raise ValueError('slice is outside its source width')
            elif e.op in ('zext', 'sext'):
                if n != 1 or e.args[0].width > e.width:
                    raise ValueError('extension cannot truncate its source')
            elif e.op == 'concat':
                if not n or sum(a.width for a in e.args) != e.width:
                    raise ValueError('concat result width must equal sum of operands')
            else:
                raise ValueError(f'unsupported bit-vector operation: {e.op}')
            active.remove(id(e))
            done.add(id(e))

        for out in self.outputs:
            visit(out.expr)
        return self

    def to_dict(self):
        """A topological node table preserves DAG sharing in a portable JSON form."""
        self.validate()
        nodes, memo = [], {}

        def add(e):
            if e not in memo:
                args = [add(a) for a in e.args]
                memo[e] = len(nodes)
                nodes.append(dict(op=e.op, width=e.width, args=args, value=e.value, name=e.name))
            return memo[e]

        roots = [dict(name=o.name, expr=add(o.expr), signed=o.signed) for o in self.outputs]
        return dict(schema='word-ir-v5', inputs=[dict(name=p.name, width=p.width, signed=p.signed) for p in self.inputs],
                    outputs=roots, nodes=nodes)

    @classmethod
    def from_dict(cls, data):
        if data.get('schema') != 'word-ir-v5':
            raise ValueError('unknown word IR schema')
        nodes = []
        for record in data['nodes']:
            children = record.get('args', [])
            if any(type(index) is not int or not 0 <= index < len(nodes) for index in children):
                raise ValueError('node table must be topological')
            nodes.append(Expr(record['op'], record['width'], tuple(nodes[i] for i in children),
                              record.get('value'), record.get('name')))
        outputs = []
        for o in data['outputs']:
            if type(o['expr']) is not int or not 0 <= o['expr'] < len(nodes):
                raise ValueError('output references an invalid node')
            outputs.append(Output(o['name'], nodes[o['expr']], o.get('signed', False)))
        return cls(tuple(Port(**p) for p in data['inputs']), tuple(outputs)).validate()

    def evaluate(self, values):
        self.validate()
        memo = {}

        def evaluate(e):
            if e in memo:
                return memo[e]
            args = [evaluate(a) for a in e.args]
            op = e.op
            if op == 'input':
                result = values[e.name]
                if type(result) is not int:
                    raise ValueError('input value must be an integer')
            elif op == 'const': result = e.value
            elif op == 'add': result = args[0] + args[1]
            elif op == 'sub': result = args[0] - args[1]
            elif op == 'mul': result = args[0] * args[1]
            elif op == 'and': result = args[0] & args[1]
            elif op == 'or': result = args[0] | args[1]
            elif op == 'xor': result = args[0] ^ args[1]
            elif op == 'not': result = ~args[0]
            elif op == 'mux': result = args[1] if args[0] else args[2]
            elif op == 'shl': result = 0 if args[1] >= e.width else args[0] << args[1]
            elif op == 'lshr': result = args[0] >> min(args[1], e.width)
            elif op == 'ashr':
                signed = args[0] - (1 << e.width) if args[0] & (1 << (e.width-1)) else args[0]
                result = signed >> min(args[1], e.width)
            elif op == 'slice': result = args[0] >> e.value
            elif op == 'zext': result = args[0]
            elif op == 'sext':
                width = e.args[0].width
                result = args[0] - (1 << width) if args[0] & (1 << (width-1)) else args[0]
            elif op == 'concat':
                result = 0
                for arg, source in zip(args, e.args):
                    result = (result << source.width) | arg
            else: raise ValueError(f'unsupported operation: {op}')
            memo[e] = result & ((1 << e.width)-1)
            return memo[e]

        return {o.name: evaluate(o.expr) for o in self.outputs}

    def write_verilog(self, path, top='top'):
        self.validate()
        top_name = _identifier(top)
        interface = self.inputs + self.outputs
        lines = [f'module {top_name}(' + ', '.join(_identifier(p.name) for p in interface) + ');']
        for direction, ports in (('input', self.inputs), ('output', self.outputs)):
            for p in ports:
                lines.append(f'  {direction} wire {"signed " if p.signed else ""}[{p.width-1}:0] {_identifier(p.name)};')
        memo, used = {}, {p.name for p in interface}
        symbols = dict(add='+', sub='-', mul='*', **{'and': '&', 'or': '|', 'xor': '^', 'shl': '<<', 'lshr': '>>'})

        def emit(e):
            if e in memo:
                return memo[e]
            if e.op == 'input':
                # Cast even signed ports to unsigned; sign is explicit in IR.
                return '$unsigned(' + _identifier(e.name) + ')'
            args = [emit(a) for a in e.args]
            name = f'__word_v5_{len(memo)}'
            while name in used:
                name += '_'
            used.add(name)
            wire = _identifier(name)
            if e.op == 'const': rhs = f"{e.width}'h{e.value:x}"
            elif e.op in symbols: rhs = f'{args[0]} {symbols[e.op]} {args[1]}'
            elif e.op == 'not': rhs = '~' + args[0]
            elif e.op == 'mux': rhs = f'{args[0]} ? {args[1]} : {args[2]}'
            elif e.op == 'ashr': rhs = f'$signed({args[0]}) >>> {args[1]}'
            elif e.op == 'concat': rhs = '{' + ', '.join(args) + '}'
            elif e.op == 'slice':
                # Use a sized source wire so part selects never target a cast.
                rhs = f'{source_wire(e.args[0], args[0])}[{e.value+e.width-1}:{e.value}]'
            elif e.op in ('zext', 'sext'):
                extra = e.width - e.args[0].width
                if not extra: rhs = args[0]
                elif e.op == 'zext': rhs = '{' + f"{extra}'b0, {args[0]}" + '}'
                else:
                    base = source_wire(e.args[0], args[0])
                    rhs = '{{' + f'{extra}{{{base}[{e.args[0].width-1}]}}' + '}, ' + args[0] + '}'
            else: raise ValueError(f'unsupported operation: {e.op}')
            lines.append(f'  wire [{e.width-1}:0] {wire};')
            lines.append(f'  assign {wire}= {rhs};')
            memo[e] = wire
            return wire

        input_wires = {}

        def source_wire(e, rendered):
            if e.op != 'input':
                return rendered
            if e not in input_wires:
                name = f'__word_v5_input_{len(input_wires)}'
                while name in used: name += '_'
                used.add(name)
                input_wires[e] = _identifier(name)
                lines.append(f'  wire [{e.width-1}:0] {input_wires[e]};')
                lines.append(f'  assign {input_wires[e]}= {rendered};')
            return input_wires[e]

        for out in self.outputs:
            value = emit(out.expr)
            lines.append(f'  assign {_identifier(out.name)}= {value};')
        lines.append('endmodule')
        Path(path).write_text('\n'.join(lines) + '\n')
        return Path(path)
