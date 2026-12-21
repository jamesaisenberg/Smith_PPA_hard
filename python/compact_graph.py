"""Compile the short incidence schedule with an odd path and eight-vertex reads."""

from array import array

import wiring as c
from darts import Tape
from joint import SITES, N, cells
from path_graph import PathGraph, check, emit
from records import EXAMPLE
from selector import ShortRoutes as Root


def contacts(root, slots, off):
    """Sort reads along the exterior return and apply the sign permutations."""
    assert off + 19 in slots and off + 19 not in root.negative
    assert all(i == off + 19 or not off < i <= off + 26 for i in slots)
    earlier = list(reversed([i for i in slots if i < off]))
    later = [i for i in slots if i > off + 26]
    labels = [0, 1] + [off + i for i in [19, 22, 23, 20, 21, 24]]
    # The six slots 8..13 in the abstract table are handled separately.
    labels.extend([None] * 6)
    for i in earlier + later:
        group = list(range(i, i + 6))
        if i > off:
            group.reverse()
        if i in root.negative:
            group = [group[t] for t in [0, 3, 4, 1, 2, 5]]
        labels.extend(group)
    return labels


def folded(control):
    """Terminal 13 is the connection back to the physical contact 24."""
    return [(7, 10), (11, 8), (9, 13)] if control else [(7, 8), (9, 10), (11, 13)]


def compile_packed(events):
    root = Root(events)
    s = 2 * len(root.moves) + 2
    h = s + 1
    children = []
    for x, (v, off, b, kind) in root.hidden.items():
        count = len(root.slots[x])
        assert kind == "select" and count > 0
        size = N + 8 * (count - 1)
        children.append((x, v, h, h + size))
        h += size
    assert h + root.end < 2**31
    w = array("i", [-1]) * (h + root.end + 1)
    emit(w, 0, root.initial(), root, h)
    del root.moves

    # A terminal becomes a degree-two junction once it has both wires.
    # Splicing it immediately leaves only current path endpoints in w.
    def join(a, b):
        assert a != b and w[a] != -2 and w[b] != -2
        if w[a] >= 0:
            w[a], a = -2, w[a]
        if w[b] >= 0:
            w[b], b = -2, w[b]
        assert a != b and w[a] != -2 and w[b] != -2
        w[a], w[b] = b, a

    # Y is physically first. Its return visits X's A signal before any
    # further y-read. Tap the program side of contacts 2 and 4 in X.
    # This is done after all command cuts, before suppression.
    X, Y = events.x, events.y
    xs, ys = root.hidden[X][1], root.hidden[Y][1]
    assert (ys, xs) == (2, 28) and root.controls[ys] == events.A
    assert xs + 1 in root.slots[events.A] and xs + 1 not in root.negative
    assert all(type(a) == bool or u == ys for u, a in root.controls.items())
    taps = {}
    for port, i in [(8, 2), (10, 4)]:
        data = h + xs + i
        program = w[data]
        assert 0 <= program < h and w[program] == data
        w[data] = w[program] = -1
        taps[port], taps[port + 1] = data, program

    it = iter(root.fixed)
    for a, b in zip(it, it):
        join(h + a if a else s, h + b if b else s)
    del root.fixed
    special_orders = {}
    for x, v, start, stop in children:
        _, off, b, kind = root.hidden[x]
        slots = root.slots.pop(x)
        size = stop - start
        special_orders[start] = range(start, stop)
        labels = contacts(root, slots, off)
        # The passive pairs (8,9),(10,11) restore the split wires.
        # For constant control, fold the fixed matching into the table.
        control = root.controls[off]

        def resolve(u):
            if u >= 0:
                return start + u
            if x == Y and -u in taps:
                return taps[-u]
            return v if u == -1 else h + labels[-u]

        for i, j in cells(len(slots) - 1):
            if x != Y and -11 <= i <= -7:
                continue
            join(resolve(i), resolve(j))
        if x != Y:

            def pin(i):
                return h + off + 24 if i == 13 else start + SITES[i - 1]

            for u, wpin in folded(control):
                join(pin(u), pin(wpin))
    assert w.count(-2) == root.end + len(children)
    ports = array("I", (s, s, w[s]))
    for i in range(h):
        j = w[i]
        if i < j and i != s and j != s:
            assert j < h and w[j] == i
            ports.extend((i, j))
    assert len(ports) == h - 2 * len(children) - 2 * len(special_orders)
    return PathGraph.convert(
        c.Graph(s, h, children, special_orders, ports, root.public)
    )


if __name__ == "__main__":
    from check_compact import lut

    check(Tape(EXAMPLE), ["0", "1"], compile_packed)
    check(
        Tape({"width": 2, "neighbors": [dict(outputs=[1, -2])] * 2}),
        ["00", "01", "10", "11"],
        compile_packed,
    )
    rows = [(2, 0), (3, 2), (0, 1), (1, 3)]
    check(
        Tape(dict(width=2, neighbors=[lut(2, f) for f in zip(*rows)])),
        ["00", "11"],
        compile_packed,
    )
