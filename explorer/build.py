"""Export the actual graph once. Derive the phases and edge overlays from checked tours."""

import json
import sys
from collections import Counter
from pathlib import Path

d = Path(__file__).resolve().parent
sys.path.insert(0, str(d.parent / "python"))
from compact_graph import compile_packed
from darts import Tape
from records import EXAMPLE
from selector import ShortRoutes as Root

p = Tape(EXAMPLE)
g = compile_packed(p)
r = Root(p)
n, h = g.order, g.hub
assert len(r.slots[p.y]) == 11 and len(r.slots[2]) == 5
assert all(b - a == 34 + 8 * (len(r.slots[i]) - 1) for i, _, a, b in g.children)
assert (p.width, len(r.moves), sum(map(len, r.slots.values())), n, h) == (
    127,
    5190,
    508,
    34992,
    17749,
)
pairs = [tuple(sorted(e)) for e in g.edges(False)]
edges = set(pairs)
assert len(edges) == len(pairs) == 122216 and all(0 <= u < v < 2 * n for u, v in edges)
degrees = Counter(x for pair in pairs for x in pair)
assert (
    Counter(degrees.values()) == {3: 69982, 17243: 2}
    and degrees[h] == degrees[h + n] == 17243
)
assert [(i, j) for i, j in pairs if i < n <= j] == [(0, n), (h, h + n)]
phases = {}
masks = [0] * len(pairs)
for k, name in enumerate(["00", "01", "10", "11"]):
    t = list(g.tour(False, *(p.endpoint(i) for i in name)))
    assert len(t) == len(set(t)) == 69984 and p.decode(g.check(False, iter(t))) == name
    cycle = {tuple(sorted(e)) for e in zip(t, t[1:] + t[:1])}
    assert len(cycle) == len(t) and cycle <= edges
    for i, e in enumerate(pairs):
        if e in cycle:
            masks[i] += 1 << k
    for half, bit in enumerate(name):
        off = half * n

        def kept(a, b):
            return (off + min(a, b), off + max(a, b)) in cycle

        phases[bit] = "".join(
            str(int(kept(a, a + 1))) for _, _, a, _ in sorted(g.children)
        )
        assert (
            phases[bit] == "".join(map(str, p.endpoint(bit)[1]))
            and phases[bit][1] == bit
        )
        assert (
            kept(123, 124)
            and kept(124, 125)
            and kept(h, h + 185)
            and not kept(124, h + 185)
        )
    if k < 2:
        (d / f"tour-{name}.txt").write_text("\n".join(map(str, t)) + "\n")
assert len({tuple(i for i, v in enumerate(masks) if v & b) for b in [1, 2, 4, 8]}) == 4
(d / "edges.csv").write_text(
    "u,v,tour00,tour01,tour10,tour11\n"
    + "".join(
        ",".join(map(str, [u, v] + [int(bool(m & b)) for b in [1, 2, 4, 8]])) + "\n"
        for (u, v), m in zip(pairs, masks)
    )
)
data = dict(
    n=n,
    h=h,
    end=g.end,
    rings=sorted(g.children),
    phases=phases,
    ports=list(g.ports),
    mask=masks,
    edges=[x for e in pairs for x in e],
    instance=EXAMPLE,
)
(d / "graph.js").write_text(
    "const G=" + json.dumps(data, separators=(",", ":")) + ";\n"
)
print(
    "Verified 69,984 vertices, 122,216 distinct edges, 4 checked cycles with different edge sets, two bridges of the cut, degrees and 8 x 127 ring phases."
)
print("Input", EXAMPLE)
print("bit 2", sorted(g.children)[1], "bit 68", sorted(g.children)[67])
print(phases, "changed edges", sum(bool(m & 1) != bool(m & 2) for m in masks))
