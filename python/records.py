"""The two lookup circuits and logical program, following LeafNames through LeafSteps.

A signed integer denotes a wire or its complement. True and False are constants.
Wire numbers start at 1 and remain in tape order until the graph is laid out.
"""

from dataclasses import dataclass
from functools import reduce

from circuit_code import translate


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


def tags(k):
    return bool(k & 2), bool(k & 1), False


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


def lookup(n, propose, left):
    """Construct the circuit on all records, including noncanonical inputs."""
    d = 2 * n + 3
    w = 1 + 2 * d if left else 3 + 3 * d
    g = Gates(w)

    def both(*args):
        return reduce(g.both, args, True)

    def any_of(*args):
        return reduce(g.either, args, False)

    def mux(c, a, b):
        return tuple(g.choose(c, i, j) for i, j in zip(a, b, strict=True))

    def mask(c, word):
        return tuple(both(c, i) for i in word)

    def cand(u):
        return tuple(tuple(f(g, u)) for f in propose)

    def adj(u, v):
        return both(
            neg(g.same(u, v)),
            any_of(*(g.same(v, x) for x in cand(u))),
            any_of(*(g.same(u, x) for x in cand(v))),
        )

    def rank(u, v):
        a = cand(u)[0]
        return both(adj(u, a), neg(g.same(v, a)))

    raw = tuple(range(1, w + 1))
    if left:
        name = mux(1, raw[1 + d :], raw[1 : 1 + d])
    else:
        name = mux(1, raw[3 + d : 3 + 2 * d], mux(2, raw[3 + 2 * d :], raw[3 : 3 + d]))
    u, v, t = name[:n], name[n : 2 * n], name[2 * n :]
    edge = both(less(g, u, v), adj(u, v))
    r, s = rank(u, v), rank(v, u)
    at = [g.same(t, tags(k)) for k in range(4)]

    def pack(k):
        return u + v + tags(k)

    if left:

        def valid(c, nm):
            return g.same(raw, (c,) + mask(neg(c), nm) + mask(c, nm))

        a, b = cand(u)
        h, j = adj(u, a), adj(u, b)
        ok = any_of(
            both(any_of(h, j), valid(False, u + u + tags(0))),
            both(edge, any_of(*(valid(bool(k % 2), pack(k)) for k in (1, 2, 3)))),
        )
        A = g.choose(at[2], neg(r), g.choose(at[3], s, True))
        T = any_of(at[2], at[3])
        D = both(at[0], any_of(h, j), neg(both(h, j, neg(g.same(a, b)))))

        def forward(x, y):
            m = mux(both(h, not x), a, b)
            orig = mux(less(g, u, m), u + m + tags(0), m + u + tags(3))
            near = mux(g.same((x,), (r,)), pack(0), pack(1))
            rest = pack(2) if y else mux(at[2], pack(1), pack(3))
            return mux(at[0], orig, mux(at[1], near, rest))

        outputs = (
            (ok, A, T, D)
            + forward(False, False)
            + forward(True, False)
            + forward(False, True)
        )
    else:

        def valid(x, y, k):
            z = both(neg(x), neg(y))
            nm = pack(k)
            return g.same(raw, (x, y, z) + mask(z, nm) + mask(x, nm) + mask(y, nm))

        ok = both(
            edge,
            any_of(
                valid(r, False, 0),
                valid(neg(r), False, 1),
                valid(False, True, 2),
                valid(s, False, 3),
            ),
        )
        outputs = (
            (ok,)
            + mux(at[0], u + u + tags(0), mux(at[3], v + v + tags(0), pack(2)))
            + mux(any_of(at[0], at[1]), pack(1), pack(3))
        )
    return Lookup(w, g.rows, outputs)


def test(a, b, c):
    return ("test", a, b, c)


def one(v):
    return test(neg(v), neg(v), neg(v))


def write(a, b, c):
    return ("write", a, b, c)


STOP = ("stop", False, False, False)


@dataclass
class Event:
    target: int
    guard: list
    main: tuple
    reverse: bool = False

    def accepts(self, tape):
        def side(op, on):
            kind, *args = op
            if kind == "stop":
                return not on
            a, b, w = (lit(tape, i) for i in args[:3])
            if kind == "select":
                y = lit(tape, args[3])
                return (a and not y) ^ (on and b and not w)
            if kind == "test":
                return not (on and a and b and w)
            return w == (on and a and b)

        ok = all(side(op, True) for op in self.guard)
        return tuple(
            ok and side(self.main, on) for on in (self.reverse, not self.reverse)
        )


class Program:
    def __init__(self, spec):
        n = spec["width"]
        require(type(n) is int and n >= 0, "expected nonnegative width")
        require(len(spec["neighbors"]) == 2, "expected two circuits")
        code = spec.get("format", "signed-and")
        require(code in ("signed-and", "circuit-code"), "unknown circuit format")
        descriptions = spec["neighbors"]
        if code == "circuit-code":
            descriptions = [translate(desc, n) for desc in descriptions]
        propose = [circuit(desc, n) for desc in descriptions]
        self.n = n
        self.left, self.right = L, R = [
            lookup(n, propose, side) for side in (True, False)
        ]
        self.A = A = L.width + len(L.gates) + 1
        self.T = T = A + 1
        self.split = B = A + 2
        self.x, self.y = x, y = B + 1, B + 2
        self.width = B + R.width + len(R.gates)
        d = 2 * n + 3

        def shift(i):
            if type(i) is bool:
                return i
            return i + B if i > 0 else i - B

        def fields(at, masks, row):
            return [write(masks[j // d], v, at + j) for j, v in enumerate(row)]

        lv, la, lt, D, *lout = L.outputs
        rv, *rout = map(shift, R.outputs)
        lg = [write(u, v, i) for i, (u, v) in enumerate(L.gates, L.width + 1)]
        lg += [write(la, la, A), write(lt, lt, T), write(A, T, B)]
        rg = [
            write(shift(u), shift(v), i)
            for i, (u, v) in enumerate(R.gates, B + R.width + 1)
        ]
        lc, rc = [one(lv)] + lg, [one(rv)] + rg
        F = [write(-x, -y, B + 3)] + fields(B + 4, [B + 3, x, y], lout) + rg
        G = fields(2, [-1, 1], rout) + lg

        def zeros(ops):
            return [one(-op[3]) for op in ops]

        def writes(base, ops):
            return [
                Event(op[3], base + ops[:k] + zeros(ops[k + 1 :]), op)
                for k, op in enumerate(ops)
            ]

        J = test(-A, x, x)
        K = [J, test(-T, y, y), test(x, y, y), test(B, -x, -y)]
        V = test(D, x, x)
        U = lc + zeros(F)
        self.events = [
            Event(x, [one(A), one(-y)] + U, STOP, True),
            Event(y, [J] + U, ("select", A, T, x, y)),
            Event(0, K + U, V),
        ]
        self.events += writes([V] + K + lc, F)
        back = [Event(1, rc + zeros(G), STOP, True)] + writes(rc, G)
        self.events += [
            Event(e.target, e.guard, e.main, not e.reverse) for e in reversed(back)
        ]
        assert sorted(e.target for e in self.events) == list(range(self.width + 1))
        self.coords = [*range(1, B + 1), x, *range(y + 1, self.width + 1), y]

    def endpoint(self, name):
        u = bits(name, self.n)
        record = (0,) + u + u + (0,) * (2 * self.n + 6)
        tape, (ok, a, t, leaf, *_) = self.left.evaluate(record)
        require(ok and leaf, "expected a leaf after filtering neighbors")
        raw = tape + (a, t, a * t, 1) + (0,) * (self.width - self.x)
        assert self.events[2].accepts(raw) == (True, False)
        return "public", raw

    def decode(self, events, given=None):
        names = []
        for event in events:
            name = "".join(map(str, event[1][1 : 1 + self.n]))
            require(self.endpoint(name) == event, "incorrect public assignment")
            names.append(name)
        if given is not None:
            require(any(u != given for u in names), "candidate repeats the known cycle")
        return names


EXAMPLE = {"width": 1, "neighbors": [{"outputs": [True]}, {"outputs": [False]}]}


# This is the literal edgeInstance of LeafSource.lean, with outputs 0 then 1.
# The running example deliberately uses the opposite proposal order.
FIXED_EDGE = {
    "width": 1,
    "format": "circuit-code",
    "neighbors": [{}, {"gates": [["true", []]], "outputs": [1]}],
}


def normalize(spec):
    p = Program(spec)
    zero = "0" * p.n
    try:
        p.endpoint(zero)
    except ValueError:
        return Program(FIXED_EDGE), zero
    return p, None
