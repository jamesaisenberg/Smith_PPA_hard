"""Quick checks independent of the large streamed graph. Run with assertions on."""

import json
from itertools import permutations, product
from pathlib import Path
from random import Random

import tables
from circuit_code import translate
from example import chord_cases, inspect, ring_example
from records import EXAMPLE, FIXED_EDGE, Gates, Program, circuit, lit, normalize


def rejects(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("expected a rejection")


def inputs():
    spec = json.loads(Path(__file__).with_name("one-edge.json").read_text())
    p = Program(spec)
    assert p.events == Program(EXAMPLE).events
    assert Program(FIXED_EDGE).endpoint("1")
    for width in (0, 1):
        fixed, ans = normalize(
            dict(width=width, format="circuit-code", neighbors=[{}, {}])
        )
        assert ans == "0" * width and fixed.events == Program(FIXED_EDGE).events
    # Both propose the complement, or only 0 proposes a different name.
    dup = {"width": 1, "neighbors": [{"outputs": [-1]}] * 2}
    assert normalize(dup)[1] is None
    assert Program(dup).endpoint("1")
    assert normalize({"width": 1, "neighbors": [{"outputs": [True]}] * 2})[1] == "0"
    # Two distinct mutual proposals at zero (flip each of two input bits).
    square = {"width": 2, "neighbors": [{"outputs": [-1, 2]}, {"outputs": [1, -2]}]}
    assert normalize(square)[1] == "00"
    rejects(Program, {"width": 1, "neighbors": [{"outputs": [0]}] * 2})
    # Refer beyond the end, omit an operand, pass surplus arguments and truncate.
    code = dict(
        gates=[
            ["and", [0]],
            ["not", []],
            ["or", [10**100, 3, 0]],
            ["false", [0]],
            ["and", [4, 1]],
        ],
        outputs=[6, 2, 1],
    )
    for i, j in product((False, True), repeat=2):
        assert circuit(translate(code, 2), 2)(Gates(2), [i, j]) == (j, False)
    rejects(p.decode, [p.endpoint("0")], "0")
    return p


def evaluate(p, tape):
    previous = False
    for i, e in enumerate(p.events):
        before, after = e.accepts(tape)
        assert previous == before, i
        previous = after
        if e.target:
            other = list(tape)
            other[e.target - 1] ^= 1
            a, b = e.accepts(other)
            assert (a != b) == (before != after)
        elif before != after:
            assert tuple(tape) == p.endpoint(str(tape[1]))[1]
    assert not previous


def complete(assignment, writes):
    """Fill a blank tape and verify both sides of every write at its own boundary."""
    t = list(assignment)
    for e in writes:
        op, x, y, w = e.main
        assert op == "write" and w == e.target and t[w - 1] == 0
        assert e.accepts(t)[e.reverse]
        t[w - 1] = int(lit(t, x) and lit(t, y))
        assert e.accepts(t)[not e.reverse]
    return t


def schedule(p):
    data = json.loads(
        (Path(__file__).resolve().parents[1] / "checks/example.json").read_text()
    )
    nodes = inspect(p)
    assert json.loads(json.dumps(ring_example())) == data["ring"]
    assert nodes == data["nodes"] and chord_cases() == data["cases"]
    assert p.width == 323 and len(p.events) == 324 and p.split == 120
    for u in "01":
        t = p.endpoint(u)[1]
        evaluate(p, t)
        assert "".join(str(t[i - 1]) for i in p.coords) == data["tapes"][int(u)]
    rand = Random(41)
    for _ in range(10):
        evaluate(p, [rand.randrange(2) for _ in range(p.width)])
    # Reconstruct each full incidence in both directions.
    mid = 3 + p.width - p.y
    for k in range(8):
        l, r = nodes[k + k % 2], nodes[k + 1 - k % 2]
        L, (_, a, b, *_) = p.left.evaluate(tuple(map(int, l["record"])))
        R, _ = p.right.evaluate(tuple(map(int, r["record"])))
        L += a, b, a * b
        start = L + R[:2] + (0,) * (len(R) - 2)
        end = L[:1] + (0,) * (len(L) - 1) + R
        evaluate(p, start)
        evaluate(p, end)
        evaluate(p, L + R)
        assert (
            complete(start, p.events[3:mid])
            == complete(end, reversed(p.events[mid:-1]))
            == list(L + R)
        )
    print(
        "Both circuit formats, zero branch, 8 incidences in both directions and all joins OK"
    )


def rotations():
    def edges(p):
        return frozenset(frozenset(e) for e in zip(p, p[1:] + p[:1]))

    all_tours = {edges(t) for t in permutations([1, 2, 3, 4])}
    assert len(all_tours) == 3
    p = (1, 2, 3, 4)
    assert edges(p) == edges(p[::-1]) == edges(p[1:] + p[:1])
    fixed = {e for e in all_tours if frozenset([1, 2]) in e}
    assert fixed == {edges(p), edges(p[:2] + p[:1:-1])}
    print("K4 rotation, reversal and answer missing the fixed edge OK")


if __name__ == "__main__":
    for f in [
        tables.clock_layers,
        tables.ordinary,
        tables.storage,
        tables.selector,
        tables.chord,
        tables.read_cell,
    ]:
        f()
    schedule(inputs())
    rotations()
