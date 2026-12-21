"""Independent exhaustive small-input and physical tests for the shorter proof."""

from itertools import product
from random import Random

from check_open import CheckOpen, cases
from compact_graph import compile_packed as graph
from darts import FIXED_EDGE, Tape, normalize, recover
from records import EXAMPLE, lit
from selector import ShortRoutes as Root


def fill(tape, ops):
    out = list(tape)
    for _, a, b, w in ops:
        assert out[w - 1] == 0
        out[w - 1] = int(lit(out, a) and lit(out, b))
    return tuple(out)


def word(u, n):
    return tuple(map(int, format(u, f"0{n}b")))


def lut(n, table):
    """Truth table to signed conjunctions. Deliberately avoid simplification."""
    gates = []

    def both(x, y):
        gates.append([x, y])
        return len(gates) + n

    out = [False] * n
    for i, v in enumerate(table):
        row = True
        for j, b in enumerate(word(i, n), 1):
            row = both(row, j if b else -j)
        for j, b in enumerate(word(v, n)):
            if b:
                out[j] = -both(-row, -out[j] if out[j] else True)
    return dict(gates=gates, outputs=out)


def check(n, rows, exhaust=False, physical=False, spec=None):
    if spec is None:
        spec = dict(width=n, neighbors=[lut(n, f) for f in zip(*rows)])
    p = Tape(spec)
    nbr = [
        list(dict.fromkeys(v for v in row if u != v and u in rows[v]))
        for u, row in enumerate(rows)
    ]
    D = [(u, v) for u, S in enumerate(nbr) for v in S]
    base = {(u, v): 2 * (u > v) + nbr[u].index(v) for u, v in D}
    col = base.copy()
    for (u, v), b in base.items():
        if b == 3:
            others = {base[v, u], base[u, nbr[u][0]]}
            col[u, v] = next(c for c in (1, 0, 2) if c not in others)
    zero = (0,) * n * 2
    V, E, R = {}, {}, {}
    for u, v in D:
        a, b = word(u, n), word(v, n)
        V[u] = (0,) + a + a + zero
        E[min(u, v), max(u, v)] = (1,) + zero + min(a, b) + max(a, b)
        j = col[u, v]
        R[u, v] = (int(j == 1), int(j == 2), int(j == 0)) + sum(
            [a + b if i == j else zero for i in range(3)], ()
        )
    if exhaust:
        for lookup, objects in (
            (p.left, set(V.values()) | set(E.values())),
            (p.right, set(R.values())),
        ):
            for s in product(range(2), repeat=lookup.width):
                assert bool(lookup.evaluate(s)[1][0]) == (s in objects)
    byleft = {s: {} for s in [*V.values(), *E.values()]}
    for (u, v), rr in R.items():
        for ll in (V[u], E[min(u, v), max(u, v)]):
            lc = rr[:2]
            assert lc not in byleft[ll]
            byleft[ll][lc] = rr
            L, (ok, a, t, *_) = p.left.evaluate(ll)
            U, (good, *_) = p.right.evaluate(rr)
            L += (a, t)
            assert ok and good
            assert fill(L + lc + (0,) * (len(U) - 2), p.F) == L + U
            assert fill(L[:1] + (0,) * (len(L) - 1) + U, p.G) == L + U
    for ll, options in byleft.items():
        _, (ok, a, t, leaf, *_) = p.left.evaluate(ll)
        assert ok and leaf == (len(options) == 1)
        for x, y in product((0, 1), repeat=2):
            accept = (a * (1 - y)) ^ (t * (1 - x))
            assert bool(accept and leaf and x) == bool(leaf and (x, y) == (1, 0))
            assert bool(accept and not (leaf and x)) == ((x, y) in options)
    if physical:
        assert len(nbr[0]) == 1

        class Tracker(CheckOpen):
            check_counts = Root.check_counts

        tests = []
        for u, v in E:
            path = [V[u], R[u, v], E[u, v], R[v, u], V[v]]
            tests += [cases(p, [dict(record=s) for s in path], k) for k in range(4)]
        Tracker(p, tests)
        g = graph(p)
        assert list(g.public) == [124]
        L = 39 * p.width + 95 * (2 * n) + 47
        M = Root(p).read_counts[0]
        r = 2 * L + 3 + 34 * p.width + 8 * (M - p.width)
        assert (
            g.hub == r
            and g.order == 2 * r - 4 * p.width + 2
            and len(g.ports) == r - 4 * p.width + 2
        )
        leaves = [format(i, f"0{n}b") for i, S in enumerate(nbr) if len(S) == 1]
        for name in leaves:
            assert p.decode(g.check(True, g.tour(True, p.endpoint(name)))) == name
        for x, y in product(leaves, repeat=2):
            decoded = g.check(False, g.tour(False, p.endpoint(x), p.endpoint(y)))
            assert p.decode(decoded) == x + y
            if "1" in x + y:
                assert recover(p, None, decoded) in set(leaves[1:])
        print(
            "Graph",
            p.width,
            2 * g.order,
            2 * g.size,
            len(g.ports),
            "tours",
            len(leaves) ** 2,
            flush=True,
        )
    return 2 * len(D)


def main():
    count = total = 0
    for rows in product(tuple(product(range(2), repeat=2)), repeat=2):
        count += 1
        total += check(1, rows, True)
    for sets in product(
        *[[s for s in product(range(4), repeat=2) if s[0] <= s[1]] for _ in range(4)]
    ):
        # All 41 simple graphs of degree at most two, all local neighbor orders.
        if not all(
            (v in sets[u]) == (u in sets[v]) for u in range(4) for v in range(4)
        ):
            continue
        if any(u == v and i != u for i, (u, v) in enumerate(sets)):
            continue
        for orders in product(
            *[[s] if i in s else [s, s[::-1]] for i, s in enumerate(sets)]
        ):
            count += 1
            total += check(2, orders)
    rng = Random(16)
    for n in (2, 3):
        for _ in range(100):
            rows = [tuple(rng.randrange(1 << n) for _ in (1, 2)) for i in range(1 << n)]
            count += 1
            total += check(n, rows)
    print(
        "Checked",
        count,
        "instances and",
        total,
        "incidences in both directions",
        flush=True,
    )
    for n in (0, 1, 3):
        bad = dict(format="circuit-code", width=n, neighbors=[{}, dict(outputs=[9999])])
        p, f = normalize(bad)
        assert p.n == 1 and recover(p, f, []) == "0" * n
    assert normalize(FIXED_EDGE)[1] is None
    check(1, [(1, 0), (1, 0)], physical=True, spec=EXAMPLE)
    check(2, [(2, 0), (3, 2), (0, 1), (1, 3)], physical=True)
    # 0--1 and 2--3, with the same proposal in both slots.
    check(
        2,
        [(1, 1), (0, 0), (3, 3), (2, 2)],
        physical=True,
        spec={"width": 2, "neighbors": [dict(outputs=[1, -2])] * 2},
    )
    print("OK")


if __name__ == "__main__":
    main()
