"""Generate shared verified numerical and combinatorial data for the companion media."""

import json
from pathlib import Path

from construction import (
    CHORD,
    CROSSED,
    DIRECT,
    REVERSE,
    compile_packed,
    pair,
    ring_into,
    summary,
)
from records import EXAMPLE, normalize, tags
from tables import (
    chord_wires,
    exterior,
    pairs,
    phase,
    read_wires,
    rename,
    run,
    trace,
)

ROOT = Path(__file__).resolve().parents[1]


def chord_cases():
    cases = []
    for i in range(1, 58):
        if i in CHORD:
            continue
        for omit in range(2):
            m = phase(i, omit, 0)
            if m is None:
                continue
            edges = [(14 + k, 14 + (k + 1) % 58) for k, cut in enumerate(m) if not cut]
            if not omit:
                edges.append((33, 39))
            edges += rename(chord_wires, lambda k: 0 if k == 14 + i else k)
            counts = [trace(range(72), edges + exterior(a))[1] for a in range(2)]
            assert min(counts) > 1
            cases.append(
                dict(
                    hole=i,
                    omit=omit,
                    keep=[k for k, b in enumerate(m) if not b],
                    loops=counts,
                )
            )
    assert len(cases) == 30
    return cases


def inspect(program):
    # Each encoded edge joins two complete tapes, reconstructed independently.
    L, R = program.left, program.right
    d = 2 * program.n + 3
    nodes = []
    tapes = []
    for k in range(9):
        left = k % 2 == 0
        u, v = int(k == 8), int(k != 0)
        name = (u, v) + tuple(map(int, tags(0 if k == 8 else k // 2)))
        color = (k // 2) % 2 if left else [0, 1, 2, 0][k // 2]
        flags = [1 - color, color] if left else [int(i == color) for i in range(3)]
        fields = sum((tuple(f * b for b in name) for f in flags), ())
        header = (color,) if left else (flags[1], flags[2], flags[0])
        tape, out = (L if left else R).evaluate(header + fields)
        assert out[0]
        nodes.append(
            dict(
                position=k,
                color=color,
                name="".join(map(str, name)),
                left=left,
                record="".join(map(str, header + fields)),
                controls=list(out[1:4]) if left else [],
            )
        )
        tapes.append((tape, out))
    for i in range(8):
        l, r = (i, i + 1) if i % 2 == 0 else (i + 1, i)
        lt, lo = tapes[l]
        rt, ro = tapes[r]
        full = lt + (lo[1], lo[2], lo[1] * lo[2]) + rt
        assert program.events[3 + len(rt) - 3].accepts(full)[1]
        assert program.events[3 + len(rt) - 2].accepts(full)[0]
        for out, other, head in [(lo, r, 4), (ro, l, 1)]:
            j = head + d * nodes[other]["color"]
            assert "".join(map(str, out[j : j + d])) == nodes[other]["name"]
    return nodes


def ring_example():
    """Four commands in Section 5, also the Later read of Section 7."""
    sockets = [-1] * 18
    ring_into(sockets, 0, pairs(8), DIRECT, 10)
    pair(sockets, 0, 10)
    wires = [(a, b) for a, b in enumerate(sockets) if a < b]
    states = run(8, DIRECT)
    results = []
    for outside in [pairs(8), [(0, 7), (1, 2), (3, 4), (5, 6)]]:
        counts = [trace(range(8), w + outside)[1] for w in states]
        gaps = []
        for k in range(5):
            j = 2 * k + 1
            active = [
                (i, (i + 1) % 10) for i in range(10) if (i if i < j else i - j) % 2 == 0
            ]
            # Move the wire at j onto terminal 0, deleting the entry at socket 0.
            opened = rename(
                [e for e in wires if 0 not in e], lambda i: 10 if i == j else i
            )
            test = opened + active + [(a + 10, b + 10) for a, b in outside]
            count = trace(range(18), test)[1]
            assert (count == 1) == ((counts[k] == 1) ^ (counts[min(k + 1, 4)] == 1))
            gaps.append(count)
        results.append(dict(outside=outside, counts=counts, gaps=gaps))
    return dict(wires=wires, commands=DIRECT, results=results)


def build():
    p, answer = normalize(EXAMPLE)
    assert answer is None
    nodes = inspect(p)
    g = compile_packed(p)
    data = dict(
        graph=summary(g),
        ring=ring_example(),
        public=next(iter(g.public)),
        width=p.width,
        left=p.split,
        right=p.width - p.split,
        events=len(p.events),
        coords=p.coords,
        nodes=nodes,
        tapes=["".join(str(p.endpoint(u)[1][x - 1]) for x in p.coords) for u in "01"],
        cases=chord_cases(),
        chord=CHORD,
        bd=chord_wires,
        cell=read_wires[1],
        storage=[run(8, w) for w in (DIRECT, REVERSE, CROSSED)],
        pairs=["00", "01", "10", "11"],
    )
    return data


if __name__ == "__main__":
    data = build()
    (ROOT / "checks" / "example.json").write_text(json.dumps(data, indent=2) + "\n")
    print(data["graph"], data["public"])
