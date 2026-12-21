"""Two incidence lookups for LEAF. An edge is replaced by its two darts and its own name."""

from circuit_code import translate
from records import (
    FIXED_EDGE,
    Gates,
    Lookup,
    bits,
    circuit,
    less,
    neg,
    require,
    write,
)


def lookup(n, propose, left, *, total_fields=False):
    """Build lookup gates. Validity gates the data in both variants.

    The comparison driver can also request Lean's values on rejected
    records. This costs additional gates and is unnecessary for the graph.
    """
    d = 2 * n
    width = 1 + 2 * d if left else 3 + 3 * d
    g = Gates(width)
    raw = tuple(range(1, width + 1))
    both, either, same = g.both, g.either, g.same

    def mux(flag, yes, no):
        return tuple(g.choose(flag, u, v) for u, v in zip(yes, no, strict=True))

    def mask(flag, word):
        return tuple(both(flag, b) for b in word)

    def info(u, v):
        # Neighbor pair in confirmed proposal order, and rank of v if adjacent.
        p, q = (f(g, u) for f in propose)

        def ok(w):
            r, s = (f(g, w) for f in propose)
            return both(neg(same(w, u)), either(same(r, u), same(s, u)))

        good, extra = ok(p), both(ok(q), neg(same(p, q)))
        first = mux(good, p, q)
        double = both(good, extra)
        live = either(good, extra)
        adjacent = either(both(good, same(p, v)), both(extra, same(q, v)))
        # A confirmed second neighbor exists exactly when double is true.
        # On a non-neighbor the default may differ from ShortUniform.
        if total_fields:
            rank = both(good, neg(same(v, p)))
        else:
            rank = both(double, neg(same(v, first)))
        return first, q, live, double, adjacent, rank

    def color(u, v):
        # Initial colors for an ascending dart are 0,1 and for descending 2,3.
        # If color 3, the other dart of this tail has rank 0, hence color 0 or 2.
        # Its reversal is ascending, hence color 0 or 1. Choose 1 if possible,
        # otherwise choose the unused member of {0,2}.
        first, _, _, _, _, rank = info(u, v)
        rev = info(v, u)[-1]
        other2 = less(g, first, u)
        down = less(g, v, u)
        is1 = both(rank, either(neg(down), neg(rev)))
        is2 = both(down, either(neg(rank), both(rev, neg(other2))))
        return (is1, is2)

    if left:
        c = raw[0]
        name = mux(c, raw[1 + d :], raw[1 : 1 + d])
        u, v = name[:n], name[n:]
        first, second, live, double, adj, _ = info(u, v)
        vertex_ok = both(live, same(u, v))
        edge_ok = both(less(g, u, v), adj)
        ok = both(
            same(raw, (c,) + mask(neg(c), name) + mask(c, name)),
            g.choose(c, edge_ok, vertex_ok),
        )
        # Isolated vertices fail vertex_ok, so the live gate can be omitted.
        odd = both(live, neg(double)) if total_fields else neg(double)
        leaf = both(neg(c), odd)
        first_dart = u + mux(c, v, first)
        next_dart = mux(c, v + u, u + second)
        a, b = color(first_dart[:n], first_dart[n:])
        x, y = color(next_dart[:n], next_dart[n:])
        A = either(leaf, either(a, x))
        T = either(b, both(neg(leaf), y))
        outputs = (
            (ok, A, T, leaf)
            + mux(either(a, b), next_dart, first_dart)
            + mux(a, first_dart, next_dart)
            + mux(b, first_dart, next_dart)
        )
    else:
        x, y, z = raw[:3]
        name = mux(x, raw[3 + d : 3 + 2 * d], mux(y, raw[3 + 2 * d :], raw[3 : 3 + d]))
        u, v = name[:n], name[n:]
        a, b = color(u, v)
        j = both(neg(a), neg(b))
        canonical = (a, b, j) + mask(j, name) + mask(a, name) + mask(b, name)
        ok = both(info(u, v)[4], same(raw, canonical))
        outputs = (ok,) + u + u + mux(less(g, u, v), u + v, v + u)
    return Lookup(width, g.rows, outputs)


class Tape:
    def __init__(self, spec):
        require(isinstance(spec, dict), "expected a circuit object")
        n = self.n = spec["width"]
        require(type(n) is int and n >= 0, "expected nonnegative width")
        require(
            spec.get("format", "signed-and") in ("signed-and", "circuit-code"),
            "unknown circuit format",
        )
        desc = spec["neighbors"]
        require(isinstance(desc, list) and len(desc) == 2, "expected two circuits")
        for raw in desc:
            require(isinstance(raw, dict), "each circuit must be an object")
            require(isinstance(raw.get("outputs", []), list), "expected an output list")
            gates = raw.get("gates", [])
            require(
                isinstance(gates, list)
                and all(isinstance(g, list) and len(g) == 2 for g in gates),
                "expected a list of gate pairs",
            )
            if spec.get("format") == "circuit-code":

                def valid(xs):
                    return isinstance(xs, list) and all(
                        type(x) is int and x >= 0 for x in xs
                    )

                require(
                    valid(raw.get("outputs", [])) and all(valid(xs) for _, xs in gates),
                    "expected lists of natural wire indices",
                )
        if spec.get("format") == "circuit-code":
            desc = [translate(raw, n) for raw in desc]
        proposal = [circuit(raw, n) for raw in desc]
        L, R = self.left, self.right = [
            lookup(n, proposal, side) for side in (True, False)
        ]
        d = 2 * n
        A = self.A = L.width + len(L.gates) + 1
        T = self.T = A + 1
        x, y = self.x, self.y = T + 1, T + 2
        p = self.width = T + R.width + len(R.gates)

        def shift(i):
            return i if type(i) is bool else i + T if i > 0 else i - T

        self.lv, a, t, self.D, *lo = L.outputs
        self.rv, *ro = map(shift, R.outputs)
        self.lg = [write(u, v, i) for i, (u, v) in enumerate(L.gates, L.width + 1)]
        self.lg += [write(a, a, A), write(t, t, T)]
        self.rg = [
            write(shift(u), shift(v), i)
            for i, (u, v) in enumerate(R.gates, T + R.width + 1)
        ]
        self.rf = [write(-x, -y, T + 3)] + [
            write([T + 3, x, y][i // d], v, T + 4 + i) for i, v in enumerate(lo)
        ]
        self.lf = [write([-1, 1][i // d], v, 2 + i) for i, v in enumerate(ro)]
        self.F, self.G = self.rf + self.rg, self.lf + self.lg
        self.coords = [*range(1, y), *range(y + 1, p + 1), y]
        assert [op[3] for op in self.F] == list(range(y + 1, p + 1))
        assert [op[3] for op in self.G] == list(range(2, T + 1))

    def endpoint(self, name):
        u = bits(name, self.n)
        raw = (0,) + u + u + (0,) * (2 * self.n)
        tape, (ok, a, t, leaf, *_) = self.left.evaluate(raw)
        require(ok and leaf and a, "the supplied name is not a leaf")
        return "public", tape + (a, t, 1) + (0,) * (self.width - self.x)

    def decode(self, decoded):
        names = []
        for item in decoded:
            u = "".join(map(str, item[1][1 : 1 + self.n]))
            require(self.endpoint(u) == item, "inconsistent tape in candidate")
            names.append(u)
        return "".join(names)


def normalize(spec):
    """For an even-degree starting name, any answer decodes to the original zero."""
    p = Tape(spec)
    _, (ok, _, _, leaf, *_) = p.left.evaluate((0,) * p.left.width)
    if not ok or not leaf:
        return Tape(FIXED_EDGE), "0" * spec["width"]
    return p, None


def recover(p, fallback, decoded):
    if fallback is not None:
        return fallback
    names = p.decode(decoded)
    require(len(names) == 2 * p.n and "1" in names, "expected a different doubled tour")
    return names[: p.n] if "1" in names[: p.n] else names[p.n :]
