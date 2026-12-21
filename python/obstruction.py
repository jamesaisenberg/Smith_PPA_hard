"""Finite obstruction to replacing the sharing step with a local pivot walk.

No limit on the number of pivot commands. See obstruction.md for the exact
hypotheses. Run with Python 3.10 or later, with assertions enabled.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def matchings(labels):
    if not labels:
        yield ()
        return
    x = min(labels)
    for y in labels - {x}:
        for rest in matchings(labels - {x, y}):
            yield ((x, y),) + rest


def signal(start, bit):
    return tuple((start + i, start + (i + 1 + 2 * bit) % 6) for i in (0, 2, 4))


def mates(edges):
    return {x: y for u, v in edges for x, y in ((u, v), (v, u))}


def vector(edges):
    return tuple(map(mates(edges).__getitem__, range(2 * len(edges))))


def passes(p, d):
    i = 0
    for _ in range(len(p) // 2 - 1):
        i = d[p[i]]
        if i == 0:
            return False
    return True


@lru_cache(maxsize=40)
def reachable(start, d, e):
    """Whole connected component for two data matchings."""
    assert passes(start, d) and passes(start, e)
    todo = [start]
    seen = {start}
    for w in todo:
        for a in range(1, len(w)):
            if not w[a]:
                continue
            z = list(w)
            z[0], z[a], z[w[0]], z[w[a]] = a, 0, w[a], w[0]
            v = tuple(z)
            if v not in seen and passes(v, d) and passes(v, e):
                todo.append(v)
                seen.add(v)
    return seen


# The four center ends are return 0, marker 1, old mate 14, new mate 15.
# With the center open, only the return is on the pivot side. The y contacts
# are in complemented order. The a contacts have their ordinary order.
OLD = ((0, 14), (1, 15))
NEW = ((0, 15), (1, 14))
THIRD_OPEN = ((14, 15),)
AY = [signal(8, a) + signal(2, 1 - y) for a, y in product(range(2), repeat=2)]


def forest(edges):
    parent = list(range(16))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for i, j in edges:
        u, v = root(i), root(j)
        if u == v:
            return None
        parent[u] = v
    return tuple(map(root, range(16)))


def endpoints(m, t):
    # On a degree-two graph, removing one edge leaves a forest iff connected.
    for i, data in enumerate(AY):
        old = i == 2
        if (forest(m + data + OLD[:1]) is not None) != old:
            return False
        if (forest(m + data + NEW[:1]) is not None) != (old ^ t):
            return False
    return True


def exterior(m, a):
    roots = forest(m + THIRD_OPEN + signal(8, a))
    assert roots is not None
    return tuple(
        next(j for j in range(8) if j != i and roots[i] == roots[j]) for i in range(8)
    )


def pad(e):
    # Insert the common dormant return, keeping the true pivot 0.
    out = list(e) + [e[0], 0]
    out[e[0]], out[0] = 8, 9
    return tuple(out)


Y0, Y1 = (vector(((0, 1),) + signal(2, 1 - y)) for y in range(2))


def switches(m):
    """Ways to change the t=1 matching into a valid t=0 matching."""
    for size in (2, 3):
        for live in combinations(m, size):
            common = tuple(p for p in m if p not in live)
            for cold in matchings(set(sum(live, ()))):
                if set(live).isdisjoint(cold) and endpoints(common + cold, False):
                    yield common, live, cold


@lru_cache(None)
def t_wiring(size):
    # Match a pair internally only if neither signal closes a circuit.
    sig = [mates(signal(1, b)) for b in (1, 0)]
    if size == 3:
        return [((), sig)]
    rows = []
    for i, j in combinations(range(1, 7), 2):
        if any(d[i] == j for d in sig):
            continue
        pair = []
        for d in sig:
            g = d.copy()
            g[d[i]], g[d[j]] = d[j], d[i]
            del g[i], g[j]
            pair.append(g)
        if pair[0] != pair[1]:
            rows.append((((i, j),), pair))
    return rows


def expand(common, live, cold):
    """Restore the six t positions in every possible way.

    Temporary labels 21..26 are the t signal. The output order is pivot,
    t, a, y, return. Use the two colored cycles to find all isomorphisms.
    """
    arcs = [mates(live), mates(cold)]
    for internal, sig in t_wiring(len(live)):
        for start in sig[0]:
            i, j = live[0][0], start
            wires = list(common) + [(20 + u, 20 + v) for u, v in internal]
            for b in [0, 1] * len(live):
                wires.append((i, 20 + j))
                i, j = arcs[b][i], sig[b][j]
            w = mates(wires)
            assert len(w) == 22

            def complete(pivot, mate):
                name = {0: 19, pivot: 0}
                name.update(zip(range(2, 14), [13, 16, 17, 14, 15, 18, *range(7, 13)]))
                name.update((20 + i, i) for i in range(1, 7))
                result = [None] * 20
                for u, x in name.items():
                    v = w[u]
                    if v in (1, mate):
                        v = w[mate if v == 1 else 1]
                    result[x] = name[v]
                return tuple(result)

            yield complete(15, 14), complete(14, 15)


IDLE = vector(tuple((i, i + 1) for i in range(0, 20, 2)))
DATA = [
    vector(((0, 19),) + signal(1, t) + signal(7, a) + signal(13, y))
    for a, t, y in product(range(2), repeat=3)
]
TESTS = [(2, 3), (2, 4), (4, 7), (4, 6)]


def can_reach(goal, i, j):
    d, e = DATA[i], DATA[j]
    assert passes(goal, d) and passes(goal, e)
    kept = [u for u in range(20) if u in (0, 19) or d[u] != e[u]]
    index = {u: k for k, u in enumerate(kept)}

    def project(p):
        def follow(u):
            v = p[u]
            while v not in index:
                v = p[d[v]]
            return index[v]

        return tuple(map(follow, kept))

    a, b = (tuple(index[q[u]] for u in kept) for q in (d, e))
    return project(goal) in reachable(project(IDLE), a, b)


def main():
    counts, failures = Counter(), Counter()
    for m in matchings(set(range(16))):
        counts["raw"] += 1
        if not endpoints(m, True):
            continue
        counts["live"] += 1
        e, f = exterior(m, 0), exterior(m, 1)
        walk = Y1 in reachable(Y0, e, f)
        assert walk == (Y1 + (9, 8) in reachable(Y0 + (9, 8), pad(e), pad(f)))
        if not walk:
            continue
        counts["walk"] += 1
        counts["equal"] += int(e == f)
        for common, live, cold in switches(m):
            counts[len(live)] += 1
            for new, old in expand(common, live, cold):
                assert [i for i, d in enumerate(DATA) if passes(new, d)] == [2, 3, 4, 7]
                assert [i for i, d in enumerate(DATA) if passes(old, d)] == [4, 6]
                for i, j in TESTS:
                    if not can_reach(old if i == 4 and j == 6 else new, i, j):
                        failures[i, j] += 1
                        break
                else:
                    raise AssertionError((m, new, old))
    assert counts == {
        "raw": 2027025,
        "live": 1728,
        "walk": 576,
        "equal": 360,
        2: 576,
        3: 10368,
    }
    assert failures == {(2, 3): 18144, (2, 4): 46872, (4, 7): 1728, (4, 6): 9288}
    print("Single-read center counts", dict(counts))
    print("First failed route test", dict(failures))
    print("Rejected all", sum(failures.values()), "expanded centers.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    main()
