"""Count blocks, commands and vertices before allocating a graph."""

import json
import sys
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
from records import normalize, one, write, test, STOP  # noqa: E402
from construction import shape  # noqa: E402


def count(program):
    slots = Counter()
    allocated = Counter()
    visited = Counter()

    def block(op):
        allocated[op[0]] += 1
        b = shape(op)
        slots.update(x for x, k in b.slots)
        return b

    def visits(b):
        return 8 + len(b.post) + len(b.finish)

    for i, e in enumerate(program.events):
        guards = e.guard
        if i == 1:
            block(one(program.A))
            block(write(True, True, program.y))
        for op in guards:
            visited["guard"] += visits(block(op))
            visited["boundary"] += visits(block(op))
        if i == 1:
            visited["boundary"] += visits(block(one(program.A)))
        if e.reverse:
            visited["boundary"] += visits(block(e.main))
        elif e.main[0] == "write":
            visited["boundary"] += visits(block(test(*([e.main[3]] * 3))))
        elif i == 1:
            visited["boundary"] += visits(block(test(program.y, program.y, program.y)))
        b = block(e.main)
        visited["main"] += 13 + (
            len(b.post) + len(b.back) - 1 if e.reverse else len(b.begin) + len(b.finish)
        )
    # The first boundary is the starting matching. Only disable it.
    visited["boundary"] -= sum(
        4 + len(shape(op).post) for op in [*program.events[0].guard, STOP]
    )
    visited["boundary"] += 4 + len(block(STOP).post)
    root = 2 * sum(visited.values()) + 2
    children = sum(
        58 + 24 * (k - 1)
        if bit == program.y
        else 8 * k + 2 + 4 * (bit not in [1, program.x])
        for bit, k in slots.items()
    )
    assert len(slots) == program.width
    f = sum(e.main[0] == "write" and not e.reverse for e in program.events)
    b = sum(e.main[0] == "write" and e.reverse for e in program.events)
    guards = sum(len(e.guard) for e in program.events)
    assert f + b == program.width - 3
    assert guards >= f * (f - 1) + b * (b - 1)
    r = root + children
    free = r - 2 * program.width - 2
    return dict(
        n=program.n,
        p=program.width,
        records=program.left.width + program.right.width,
        lookup=len(program.left.gates) + len(program.right.gates),
        blocks=sum(allocated.values()),
        steps=len(program.events),
        forward=f,
        backward=b,
        guards=guards,
        reads=sum(slots.values()),
        commands=sum(visited.values()),
        costs=dict(visited),
        root=root,
        children=children,
        vertices=2 * (r + free + 2),
        edges=3 * (r + free + 1) + (free + 1),
    )


def series():
    rows = []
    for n in [1, 2, 3, 4, 6, 8]:
        p, _ = normalize(
            {
                "width": n,
                "neighbors": [
                    {"outputs": [False] * (n - 1) + [bit]} for bit in [True, False]
                ],
            }
        )
        row = count(p)
        print(row, flush=True)
        rows.append(row)
    g = json.loads((ROOT / "checks/example.json").read_text())["graph"]
    assert (
        rows[0]["forward"] == 201
        and rows[0]["backward"] == 119
        and rows[0]["guards"] == 100736
        and rows[0]["commands"] == g["root_commands"]
        and rows[0]["vertices"] == g["ordinary_vertices"]
        and rows[0]["edges"] == g["ordinary_edges"]
    )
    return rows


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(json.dumps(series(), indent=2) + "\n")
