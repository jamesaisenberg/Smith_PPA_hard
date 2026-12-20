"""Check the article's additional examples and certificates against the sources."""

import re
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions when checking the manuscript.")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
import tables as t

tex = (ROOT / "paper/smith.tex").read_text()
lean = ROOT / "lean/SmithOdd"


def statement():
    name = "theorem all_instances_and_all_tours :"
    header = (
        name + (lean / "TwoHubs.lean").read_text().split(name)[1].split(" := by")[0]
    )
    assert header in tex
    print("Appendix C matches the Lean theorem header.")


def cuts():
    tables = [
        [tuple(map(int, ab)) for ab in re.findall(r"\((\d+),(\d+)\)", block)]
        for block in re.findall(
            r"\\begin\{Verbatim\}\[.*?\]\n(.*?)\\end\{Verbatim\}", tex, re.S
        )
        if block.startswith("(")
    ]
    assert tables == [t.chord_wires, t.read_wires[1]]
    mask = {
        int(j): (int(a0), int(a1))
        for j, a1, a0 in re.findall(
            r"\| (\d+) => if a then (\d+) else (\d+)",
            (lean / "ChordChild.lean").read_text(),
        )
    }
    rows = re.findall(r"^ *(\d+) +([A-F0-9]{18}) +([A-F0-9]{18})$", tex, re.M)
    assert len(rows) == len(mask) == 30
    assert {int(j): (int(a, 16), int(b, 16)) for j, a, b in rows} == mask
    seen = set()
    for j in range(1, 58):
        if j in (19, 25):
            continue
        for c, wrap in t.bits(2):
            m = t.phase(j, c, wrap)
            if m is None:
                continue
            assert (j % 2 == 0) == bool(c) and j not in seen
            seen.add(j)
            edges = t.rename(tables[0], lambda i: 0 if i == 14 + j else i)
            edges += [(14 + i, 14 + (i + 1) % 58) for i in range(58) if not m[i]]
            if not c:
                edges.append((33, 39))
            for a, bits in enumerate(mask[j]):
                assert bits & 1 and bits & 0x3FFF != 0x3FFF
                for u, v in edges + t.exterior(a):
                    assert (bits >> u) % 2 == (bits >> v) % 2, (j, a, u, v)
    assert seen == mask.keys()
    print("All 60 printed cuts match Lean and separate the physical diagrams.")


def core_holes(names):
    """Enumerate active exits of the initial 16-cycle in Appendix A."""
    cases = {}
    for j, label in enumerate(names):
        if not label:
            continue
        for omit_chord in (False, True):
            # The wrap edge at the active entry must be kept.
            m, previous = [], 0
            for i in range(16):
                need = 1 - int(i in (0, j)) - int(omit_chord and i in (1, 7))
                previous = need - previous
                m.append(previous)
            if previous or not set(m) <= {0, 1}:
                continue
            edges = [(0 if i == j else 14 + i, k) for i, k in enumerate(names) if k]
            edges += [(14 + i, 14 + (i + 1) % 16) for i in range(16) if not m[i]]
            if not omit_chord:
                edges.append((15, 21))
            paths, loops = t.trace(range(30), edges, range(14))
            assert not loops and j not in cases
            cases[j] = [t.trace(range(14), paths + t.exterior(a))[1] for a in (0, 1)]
    assert list(cases) == [2, 3, 4, 5, 6, 9, 11, 13, 15]
    assert list(cases.values()) == [[2, 3]] + [[2, 2]] * 8
    for values in (list(cases), *zip(*cases.values())):
        assert "$" + ",".join(map(str, values)) + "$" in tex


def expand(cells):
    """Reconstruct Appendix A, expanding the cycle before renumbering its vertices.

    Integers are positions. Tuples are external terminals, kept distinct from
    positions until the physical diagram has been built.
    """

    def port(i):
        return ("terminal", i)

    order = list(range(16))
    names = [0, None, 2, 8, 9, 6, 3, None, 5, 7, 4, 1, 12, 13, 10, 11]
    assert ",".join("-" if i is None else str(i) for i in names) in tex.replace(
        r"\;", ""
    )
    if not cells:
        core_holes(names)
    mate = {}

    def wire(u, v):
        mate[u], mate[v] = v, u

    for i, label in enumerate(names):
        if label:
            wire(i, port(label))

    def passive(y):
        outward = [port(0)] + [p for p in mate if isinstance(p, tuple)]
        edges = [
            (a, b)
            for a, b in mate.items()
            if isinstance(a, int) and (isinstance(b, tuple) or a < b)
        ]
        edges += [
            (a, b)
            for a, b in mate.items()
            if isinstance(a, tuple) and isinstance(b, tuple) and a < b
        ]
        edges += [(0, port(0)), (1, 7)]
        edges += [
            (order[i], order[(i + 1) % len(order)]) for i in range(1 - y, len(order), 2)
        ]
        paths, loops = t.trace(order + outward, edges, outward)
        assert not loops
        return t.normal(t.rename(paths, lambda p: p[1]))

    def insert(y, a, b):
        before, unchanged = passive(y), passive(1 - y)
        d = dict(before)[0]
        q, r = mate[port(d)], mate[port(a)]
        x = len(order)
        new = list(range(x, x + 6))
        if y:
            order.extend(reversed(new))
        else:
            order[1:1] = new
        wire(x, x + 5)
        wire(x + 1, port(d))
        wire(x + 2, q)
        wire(x + 3, port(a))
        wire(x + 4, r)
        assert passive(y) == t.normal(t.step(before, (a, b)))
        assert passive(1 - y) == unchanged

    words = [[(12, 1), (10, 13), (1, 11)], [(8, 2), (6, 9), (5, 7), (1, 4)]]
    for y, word in enumerate(words):
        assert "".join(f"({a},{b})" for a, b in passive(y)) in tex
        assert "".join(f"({a},{b})" for a, b in word) in tex
        for a, b in word:
            assert all(
                t.trace(range(14), passive(y) + t.exterior(u))[1] == 1 for u in (0, 1)
            )
            insert(y, a, b)
        assert passive(y) == t.normal(
            [(0, 1), (8, 9), (10, 11), (12, 13)] + t.signal(2, 1 - y)
        )
        assert all(
            t.trace(range(14), passive(y) + t.exterior(u))[1] == 1 for u in (0, 1)
        )
    expected = t.chord_wires.copy()
    for i in range(cells):
        offset = 14 + 6 * i
        for u, v in t.signal(offset, 0):
            wire(port(u), port(v))
        for a, b in [(5, 4), (3, 2), (7, 6), (1, 4)]:
            insert(1, a if a < 2 else offset + a - 2, offset + b - 2)
        start = 72 + 24 * i
        expected = t.rename(expected, lambda v: start + 3 if v == 1 else v)

        def relabel(v):
            if v == 30:
                return 1
            if v >= 24:
                return port(offset + v - 24)
            return start + v

        expected += t.rename(t.read_wires[1], relabel)
    assert len(order) == 58 + 24 * cells and (order.index(1), order.index(7)) == (
        19,
        25,
    )

    def pos(v):
        if isinstance(v, int):
            return 14 + order.index(v)
        return v[1] if v[1] < 14 else v

    assert len(mate) == 2 * len(expected)
    assert {frozenset((pos(u), pos(v))) for u, v in mate.items()} == set(
        map(frozenset, expected)
    )


def trace_example(edges):
    """Check the seven printed paths against the opened selector diagram."""
    ports = [0, 5, 21, 24, 25, 22, 23, 26, 30, 31, 32, 33, 34, 35]
    assert ",".join(map(str, ports)) in tex
    rows = re.findall(r"^\$\((\d+),(\d+)\)\$ & \$([\d,]+)\$", tex, re.M)
    assert [(int(i), int(j)) for i, j, _ in rows] == t.normal(t.exterior(0))
    covered, walked = [], []
    for i, j, labels in rows:
        path = list(map(int, labels.split(",")))
        assert (path[0], path[-1]) == (ports[int(i)], ports[int(j)])
        covered.extend(path)
        walked.extend(zip(path, path[1:]))
    assert sorted(covered) == list(range(38))
    assert t.normal(walked) == t.normal(edges)
    print("The worked exterior uses every selector label and edge exactly once.")


def routes():
    program = [
        (2, 3),
        (10, 11),
        (3, 1),
        (28, 29),
        (15, 14),
        (16, 17),
        (24, 25),
        (17, 15),
        (28, 14),
        (3, 29),
    ]
    g = [0, 3, 4, 5, 8, 9, 14, 17, 22, 23, 18, 19, 28, 29]
    w = t.run(38, program)[-1]
    free = [(u, v) for u, v in w if max(u, v) < 29 and not (u in g and v in g)]
    for T, x, A, y in t.bits(4):
        data = t.signal(1, T) + t.signal(7, x) + t.signal(15, A) + t.signal(21, y)
        data += [(13, 14), (27, 28)]
        signals = t.signal(1, T * (1 - x)) + t.signal(7, 1 - A * (1 - y))
        assert t.trace(range(1, 29), free + data, g[1:-1]) == (
            t.normal(t.rename(signals, g.__getitem__)),
            0,
        )
    retained = t.normal(
        t.step(t.run(38, program + t.rename(t.route_b, g.__getitem__))[-1], (5, 4))
    )
    retained.remove((0, 5))
    ports = [0, 5, 21, 22, 23, 24, 25, 26]
    outside = []
    for a in (0, 1):
        data = [(0, 37), (13, 14), (27, 28), (35, 36)]
        data += t.signal(1, 1) + t.signal(7, 0) + t.signal(15, a) + t.signal(29, a)
        if a == 0:
            reserved = {(30, 31), (32, 33), (34, 35)}
            trace_example([e for e in retained if e not in reserved] + data)
        paths, loops = t.trace(range(38), retained + data, ports)
        assert not loops
        exterior = t.normal(t.rename(paths, ports.index))
        assert "".join(f"({u},{v})" for u, v in exterior) in tex
        outside.append(exterior)

    def counts(m):
        return [t.trace(range(8), m + e)[1] for e in outside]

    seq = t.run(8, [(5, 4), (3, 2), (1, 4), (6, 7), (4, 3), (1, 7)])
    assert list(map(counts, seq)) == [[1, 1], [2, 1]] + [[1, 1]] * 5
    state = seq[0]
    for only in [(6, 7), (1, 7)]:
        moves = [
            (u, v)
            for a, b in state
            if a and b
            for u, v in [(a, b), (b, a)]
            if counts(t.step(state, (u, v))) == [1, 1]
        ]
        assert moves == [only] and t.normal(state) != t.normal(seq[-1])
        state = t.step(state, only)
    assert t.normal(state) == seq[0]
    print("Selector signals and both eight-terminal obstruction tests agree.")


if __name__ == "__main__":
    statement()
    cuts()
    routes()
    for size in (0, 1, 2):
        expand(size)
    print(
        "The 16-cycle construction reproduces all base wires and two successive cells."
    )
