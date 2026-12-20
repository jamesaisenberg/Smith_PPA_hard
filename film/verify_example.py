"""Verify every solution of the small graph and extract the literal zooms."""

import json
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
from records import normalize  # noqa: E402
from construction import compile_packed, summary  # noqa: E402


def cycle(path):
    return frozenset(tuple(sorted(edge)) for edge in zip(path, path[1:] + path[:1]))


def tiny():
    # h,a,b,s on the left, followed by h',a',b',s' on the right.
    edges = {
        (base + a, base + b)
        for base in (0, 4)
        for a in range(4)
        for b in range(a + 1, 4)
        if (a, b) != (0, 3)
    }
    edges.update([(0, 4), (3, 7)])
    assert all(sum(v in e for e in edges) == 3 for v in range(8))
    actual = {cycle((0,) + p) for p in permutations(range(1, 8))}
    actual = {c for c in actual if c <= edges}
    paths = [(0, 1, 2, 3), (0, 2, 1, 3)]
    expected = {
        str(i) + str(j): cycle(a + tuple(v + 4 for v in reversed(b)))
        for i, a in enumerate(paths)
        for j, b in enumerate(paths)
    }
    assert len(actual) == 4 and set(expected.values()) == actual
    for code, c in expected.items():
        decoded = (int((0, 2) in c), int((4, 6) in c))
        assert code == "%d%d" % decoded
        assert (1 in decoded) == (c != expected["00"])
    print("Eight vertices, twelve edges, four tours, three alternatives.")


def zoom():
    data = json.loads((ROOT / "checks/example.json").read_text())
    spec = json.loads((ROOT / "python/one-edge.json").read_text())
    program, shortcut = normalize(spec)
    assert shortcut is None
    graph = compile_packed(program)
    assert summary(graph) == data["graph"]
    (public,) = graph.public
    assert data["public"] == public
    h, s, n = graph.hub, graph.s, graph.order
    k = graph.ports.index(public)
    mate = k + (1 if k % 2 else -1)
    x, _, first, last = graph.children[1]
    assert x == 2 and first not in graph.special and last > first + 3
    for name in "01":
        event = program.endpoint(name)
        bits = event[1]
        assert bits[1] == int(name)
        assert data["tapes"][int(name)] == "".join(
            str(bits[i - 1]) for i in program.coords
        )
        assert bits[:11] == tuple(map(int, data["nodes"][8 * int(name)]["record"]))
        assert bits[program.split :] == (1,) + (0,) * (
            program.width - program.split - 1
        )
        assert program.events[2].accepts(bits) == (True, False)
        assert program.decode([event]) == [name]
    return dict(
        public=public,
        port=h + k,
        mate=h + mate,
        owner=graph.ports[mate],
        start=s,
        hub=h,
        second=first,
        offset=n,
    )


if __name__ == "__main__":
    tiny()
    if "--full" in sys.argv:
        actual = zoom()
        path = Path(__file__).with_name("zoom.json")
        if "--write" in sys.argv:
            path.write_text(json.dumps(actual, indent=2) + "\n")
        assert actual == json.loads(path.read_text())
        print("Public wire, hub, start, second ring and both tapes agree.")
