"""Verify the one-edge data independently of the compiler and the movie build."""

import csv
import json
from collections import Counter
from pathlib import Path

base = Path(__file__).resolve().parents[1]
folder = base / "explorer"
if not __debug__:
    raise RuntimeError("Assertions are required")
g = json.loads((folder / "graph.js").read_text().strip()[8:-1])
n = g["n"]
h = g["h"]
assert (n, h) == (34992, 17749)
cycles = [set() for i in range(4)]
all_edges = set()
deg = Counter()
with (folder / "edges.csv").open() as f:
    rows = csv.reader(f)
    assert next(rows) == ["u", "v", "tour00", "tour01", "tour10", "tour11"]
    for i, row in enumerate(rows):
        u, v, *f = map(int, row)
        assert 0 <= u < v < 2 * n and (u, v) not in all_edges
        assert g["edges"][2 * i : 2 * i + 2] == [u, v] and g["mask"][i] == sum(
            b << j for j, b in enumerate(f)
        )
        deg.update((u, v))
        all_edges.add((u, v))
        for j, b in enumerate(f):
            if b:
                cycles[j].add((u, v))
assert (
    len(all_edges) == 122216
    and Counter(deg.values()) == {3: 69982, 17243: 2}
    and deg[h] == deg[h + n] == 17243
)
assert len(cycles[0] ^ cycles[1]) == 1762
for j, E in enumerate(cycles):
    adj = [[] for _ in range(2 * n)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(w) == 2 for w in adj)
    seen = set()
    p = -1
    u = 0
    while u not in seen:
        seen.add(u)
        p, u = u, adj[u][0] if adj[u][0] != p else adj[u][1]
    assert u == 0 and len(seen) == 2 * n
    if j < 2:
        tour = list(map(int, (folder / f"tour-0{j}.txt").read_text().split()))
        assert len(tour) == len(set(tour)) == 2 * n and E == {
            tuple(sorted(t)) for t in zip(tour, tour[1:] + tour[:1])
        }
    for half, bit in enumerate(f"{j:02b}"):
        phase = "".join(
            str(int((a + half * n, a + half * n + 1) in E)) for k, m, a, b in g["rings"]
        )
        assert (
            phase == g["phases"][bit] and phase[1:3] == bit * 2 and phase[66:68] == "10"
        )
        assert all((a + half * n, a + 1 + half * n) in E for a in [123, 124])
print(
    "Verified all edge rows, degree counts, four spanning cycles, two vertex lists, public gap and 1016 ring readings."
)
