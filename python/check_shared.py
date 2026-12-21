"""Trace actual wire endpoints for every y-hole in the one-edge graph.

This bypasses the predicted exterior and never uses the local suppression
identities. The paths a--p_a--p_b--b are represented by their endpoints.
"""

from collections import Counter
from itertools import product

from compact_graph import compile_packed
from darts import Tape
from joint import TIPS
from records import EXAMPLE


def run():
    p = Tape(EXAMPLE)
    g = compile_packed(p)
    ((_, marker, first, stop),) = [r for r in g.children if r[0] == p.y]
    assert (g.hub, marker, stop - first) == (17749, 84, 114)
    n = stop - first
    l, r = TIPS
    wires = list(zip(g.ports[1::2], g.ports[2::2]))
    holes = [j for j in range(1, n) if j not in TIPS and (j % 2 or l < j < r)]
    assert len(holes) == 58

    def circuits(tape, j):
        parent = list(range(g.hub))
        degree = bytearray(g.hub)

        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        def edge(u, v):
            degree[u] += 1
            degree[v] += 1
            parent[root(u)] = root(v)

        # Root gap at the marker. Every bit other than y is passive.
        for i in range(g.end):
            if i % 2 == int(i < marker):
                edge(i, i + 1)
        for bit, m, a, b in g.children:
            if bit == p.y:
                continue
            edge(m, a)
            edge(a + l, a + r)
            for i in range(a + 1 - tape[bit - 1], b, 2):
                edge(i, i + 1 if i + 1 < b else a)
        if j % 2:
            edge(first + l, first + r)
            gaps = [0, j, n]
        else:
            gaps = [0, l, j, r, n]
        for u, v in zip(gaps, gaps[1:]):
            for i in range(u, v, 2):
                edge(first + i, first + (i + 1) % n)
        for a, b in wires:
            edge(0 if a == first + j else a, 0 if b == first + j else b)
        assert min(degree) == max(degree) == 2
        return sum(i == v for i, v in enumerate(parent))

    # Left guard satisfied, F-targets zero. All three offered pairs, both x.
    ntested = 0
    for record, x in product(["00000", "10001", "01100"], (0, 1)):
        left, (ok, a, t, *_) = p.left.evaluate(tuple(map(int, record)))
        assert ok
        tape = left + (a, t, x) + (0,) * (p.width - p.x)
        counts = Counter(circuits(tape, j) for j in holes)
        assert min(counts) >= 2
        if t and not x:
            assert counts == ({2: 58} if a else {2: 57, 3: 1})
        print("A,T,x =", a, t, x, "circuits", dict(counts))
        ntested += sum(counts.values())
    print("Assembled one-edge graph rejected all", ntested, "tested active y-holes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    run()
