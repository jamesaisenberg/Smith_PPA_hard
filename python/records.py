"""Signed gates, evaluation, and the two example inputs.

A signed integer denotes a wire or its complement. True and False are constants.
Wire numbers start at 1 and remain in tape order until the graph is laid out.
"""

from dataclasses import dataclass


def neg(x):
    return not x if type(x) == bool else -x


class Gates:
    def __init__(self, inputs):
        self.inputs = inputs
        self.rows = []
        self.known = {}

    def both(self, a, b):
        if type(a) == bool:
            return b if a else False
        if type(b) == bool:
            return a if b else False
        if a == b:
            return a
        if a == -b:
            return False
        key = tuple(sorted((a, b)))
        if key not in self.known:
            self.rows.append(key)
            self.known[key] = self.inputs + len(self.rows)
        return self.known[key]

    def either(self, a, b):
        return neg(self.both(neg(a), neg(b)))

    def choose(self, c, a, b):
        if type(a) == type(b) and a == b:
            return a
        return self.either(self.both(c, a), self.both(neg(c), b))

    def same(self, A, B):
        assert len(A) == len(B)
        v = True
        for a, b in zip(A, B):
            v = self.both(v, self.choose(a, b, neg(b)))
        return v


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bits(name, width):
    require(
        isinstance(name, str) and len(name) == width and set(name) <= {"0", "1"},
        "expected a fixed-width binary name",
    )
    return tuple(map(int, name))


def circuit(description, width):
    """Signed input and gate numbers are local to this invocation."""
    gates = description.get("gates", [])
    outputs = description["outputs"]
    require(len(outputs) == width, "incorrect number of circuit outputs")

    def evaluate(g, inputs):
        wires = list(inputs)

        def get(lit):
            if type(lit) is bool:
                return lit
            require(
                type(lit) is int and 1 <= abs(lit) <= len(wires),
                "a literal must refer to an input or earlier gate",
            )
            value = wires[abs(lit) - 1]
            return value if lit > 0 else neg(value)

        for x, y in gates:
            wires.append(g.both(get(x), get(y)))
        return tuple(get(o) for o in outputs)

    return evaluate


def lit(a, i):
    return i if type(i) is bool else bool(a[abs(i) - 1]) ^ (i < 0)


def read_row(row, inputs):
    return tuple(int(lit(inputs, i)) for i in row)


def less(g, a, b):
    out = False
    for i, j in reversed(list(zip(a, b))):
        out = g.choose(i, g.both(j, out), g.either(j, out))
    return out


@dataclass
class Lookup:
    width: int
    gates: list
    outputs: tuple

    def evaluate(self, raw):
        assert len(raw) == self.width
        tape = list(raw)
        for u, v in self.gates:
            tape.append(int(lit(tape, u) and lit(tape, v)))
        return tuple(tape), read_row(self.outputs, tape)


def write(a, b, c):
    return ("write", a, b, c)


@dataclass
class Event:
    target: int
    guard: list
    main: tuple
    reverse: bool = False


EXAMPLE = {"width": 1, "neighbors": [{"outputs": [True]}, {"outputs": [False]}]}


# This is the literal edgeInstance of LeafSource.lean, with outputs 0 then 1.
# The running example deliberately uses the opposite proposal order.
FIXED_EDGE = {
    "width": 1,
    "format": "circuit-code",
    "neighbors": [{}, {"gates": [["true", []]], "outputs": [1]}],
}
