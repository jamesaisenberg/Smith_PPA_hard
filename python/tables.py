#!/usr/bin/env python3
"""Recompute the finite matching tests in the accompanying article.

Run with Python 3.10+ (standard library only). This checks the literal wiring
tables by tracing paths, independently of the cut certificates in Lean. It
does not check the general ring proof, the induction, or polynomial time.
"""

from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled for this checker.")


def bits(n):
    return product((0, 1), repeat=n)


def rename(edges, f):
    return [(f(a), f(b)) for a, b in edges]


def pairs(size):
    return [(a, a + 1) for a in range(0, size, 2)]


def signal(i, b):
    return [(i + k, i + (k + 1 + 2 * b) % 6) for k in (0, 2, 4)]


def normal(edges):
    return sorted(tuple(sorted(e)) for e in edges)


def matching(edges, size):
    assert sorted(v for e in edges for v in e) == list(range(size))


def trace(vertices, edges, ports=()):
    """Compute all components. If ports are given, pair them and count loops."""
    adj = {v: [] for v in vertices}
    ports = set(ports)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert ports <= adj.keys()
    assert all(len(ns) == 2 - int(v in ports) for v, ns in adj.items())
    paths, loops = [], 0
    while adj:
        front, ends = [next(iter(adj))], []
        while front:
            v = front.pop()
            if v in adj:
                front.extend(adj.pop(v))
                if v in ports:
                    ends.append(v)
        if ends:
            assert len(ends) == 2
            paths.append(tuple(ends))
        else:
            loops += 1
    return normal(paths), loops


def step(w, cmd):
    a, b = cmd
    assert 0 not in cmd and a != b and tuple(sorted(cmd)) in normal(w)
    d = next(u + v for u, v in w if 0 in (u, v))
    out = [(0, a), (d, b)] + [e for e in w if 0 not in e and a not in e]
    matching(out, 2 * len(w))
    return out


def run(size, word):
    history = [pairs(size)]
    for cmd in word:
        history.append(step(history[-1], cmd))
    return history


def rows(size, before, center, after):
    old, new = run(size, before), run(size, after)
    assert normal(step(old[-1], center)) == normal(new[-1])
    return old, new, step(old[-1], center[::-1])


def check(rows_, passes, left, right):
    old, new, third = rows_
    for history, wanted in [(old, left), (new, right)]:
        assert passes(history[-1]) == wanted
        if wanted:
            assert all(map(passes, history))
    assert passes(third) == (left ^ right)


route_b = [(10, 11), (9, 8), (5, 4), (1, 11)]
route_a = [(4, 5), (8, 9), (5, 1), (2, 3), (10, 11), (3, 5), (8, 1), (5, 10), (2, 11)]
gate = [(2, 3), (8, 9), (3, 1)]


def ordinary():
    pos = [0, 3, 4, 5, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21].__getitem__
    head = gate + [(4, 5), (16, 17), (5, 3), (18, 19)]
    test = rows(24, head, (11, 10), head + [(11, 10)])
    stop = rows(24, [], (23, 22), [(23, 22)])
    write = rows(24, gate + rename(route_b, pos), (4, 5), gate + rename(route_a, pos))
    pad = [(13, 14), (21, 22), (23, 24)]
    for b in (0, 1):
        flip = [0, 3, 4, 1, 2, 5].__getitem__
        assert normal(rename(signal(0, b), flip)) == normal(signal(0, 1 - b))
    for x, y, z in bits(3):
        data = signal(1, x) + signal(7, y) + signal(15, z) + pad

        def passes(w):
            return trace(range(25), w + data, [0, 24])[1] == 0

        check(test, passes, True, not (x and y and z))
        check(stop, passes, True, False)
        check(write, passes, not z, z == x * y)
        # Expose one occurrence of a dormant signal.
        for i in [1, 7, 15]:
            other = [e for e in data if not i <= e[0] < i + 6]
            ports = [0, *range(i, i + 6), 24]
            expected = [(0, i), (i + 1, i + 2), (i + 3, i + 4), (i + 5, 24)]
            assert trace(range(25), pairs(24) + other, ports) == (expected, 0)
    for x, y in bits(2):
        third = normal(write[2])
        third.remove((0, 5))
        partial = third + signal(1, x) + signal(7, y) + pad
        paths, loops = trace(range(1, 25), partial, [5, *range(15, 21), 24])
        if x and y:
            assert not loops and paths == [(5, 15), (16, 18), (17, 19), (20, 24)]
        else:
            assert loops
    print(
        "Ordinary blocks: all 8 inputs, protected prefixes, open writes, dormant inputs OK"
    )


def storage():
    modes = [
        ([(2, 3), (4, 5), (6, 7), (1, 3)], [(0, 7), (1, 2), (3, 4), (5, 6)]),
        ([(5, 4), (3, 2), (7, 6), (1, 4)], [(0, 2), (1, 7), (3, 4), (5, 6)]),
        (
            [(5, 4), (3, 2), (1, 4), (6, 7), (4, 3), (1, 7)],
            [(0, 7), (1, 2), (3, 5), (4, 6)],
        ),
    ]
    for word, outside in modes:
        hist = run(8, word)
        assert normal(hist[-1]) == normal([(0, 1)] + signal(2, 1))
        assert all(trace(range(8), w + outside)[1] == 1 for w in hist)
    print("Storage: all three words and their prefixes OK")


def exterior(a):
    extra = [(1, 2), (3, 5), (4, 6)] if a else [(1, 5), (2, 6), (3, 4)]
    return [(0, 13)] + extra + signal(7, a)


def selector():
    prep = [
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
    site = [0, 3, 4, 5, 8, 9, 14, 17, 22, 23, 18, 19, 28, 29].__getitem__
    sel = rows(38, prep + rename(route_b, site), (4, 5), prep + rename(route_a, site))
    for w in sel[0] + sel[1] + [sel[2]]:
        assert set(pairs(38)[15:]) <= set(normal(w))
    ports = [0, 5, 21, 24, 25, 22, 23, 26, 30, 31, 32, 33, 34, 35]
    for a, t, x in bits(3):
        data = (
            [(0, 37), (13, 14), (27, 28), (35, 36)]
            + signal(1, t)
            + signal(7, x)
            + signal(15, a)
            + signal(29, a)
        )
        change = t * (1 - x)
        for y in (0, 1):
            old = a * (1 - y)
            check(
                sel,
                lambda w: trace(range(38), w + data + signal(21, y))[1] == 1,
                old,
                old ^ change,
            )
        opened = normal(sel[2])
        for e in [(0, 5), (30, 31), (32, 33), (34, 35)]:
            opened.remove(e)
        paths, loops = trace(range(38), opened + data, ports)
        if change:
            assert not loops and paths == normal(rename(exterior(a), ports.__getitem__))
        else:
            assert loops
    print("Selector: all 16 inputs, protected prefixes and 8 open exteriors OK")


chord_wires = [
    (35, 49),
    (37, 55),
    (38, 51),
    (40, 61),
    (43, 19),
    (44, 31),
    (46, 25),
    (47, 29),
    (27, 32),
    (30, 23),
    (21, 26),
    (24, 17),
    (15, 20),
    (18, 67),
    (53, 48),
    (50, 57),
    (59, 54),
    (56, 63),
    (65, 60),
    (62, 69),
    (71, 66),
    (2, 34),
    (8, 58),
    (9, 36),
    (6, 64),
    (3, 52),
    (5, 70),
    (7, 41),
    (4, 42),
    (1, 68),
    (12, 22),
    (13, 45),
    (10, 16),
    (11, 28),
]


def phase(j, c, wrap):
    prev = wrap
    omitted = []
    for i in range(58):
        need = 1 - int(j != 0 and i in (0, j)) - int(c and i in (19, 25))
        prev = need - prev
        if prev not in (0, 1):
            return None
        omitted.append(prev)
    return omitted if prev == wrap else None


def chord():
    matching([(0, 14), (33, 39)] + chord_wires, 72)
    active, passive = [], []
    for j in range(58):
        if j in (19, 25):
            continue
        for c, wrap in bits(2):
            m = phase(j, c, wrap)
            if m is None:
                continue
            edges = [(14 + i, 14 + (i + 1) % 58) for i in range(58) if not m[i]]
            if not c:
                edges.append((33, 39))
            if not j:
                y = 1 - m[0]
                passive.append((y, c))
                edges += [(0, 14)] + chord_wires
                target = [(0, 1), (8, 9), (10, 11), (12, 13)] + signal(2, 1 - y)
                assert trace(range(72), edges, range(14)) == (normal(target), 0)
            else:
                active.append((j, c))
                edges += rename(chord_wires, lambda i: 0 if i == 14 + j else i)
                paths, _ = trace(range(72), edges, range(14))
                for a in (0, 1):
                    # At least two different components contain terminals.
                    assert trace(range(14), paths + exterior(a))[1] > 1
    assert sorted(passive) == [(0, 0), (1, 0)]
    assert sorted(active) == (
        sorted(
            [(j, 0) for j in range(1, 58, 2) if j not in (19, 25)]
            + [(20, 1), (22, 1), (24, 1)]
        )
    )
    print(
        "Chord: 2 passive patterns, 27 + 3 active holes, both exteriors disconnected OK"
    )


# Only index 1 (reverse order) is used in the construction. The trace check
# also exercises the alternative orientation at index 0.
read_wires = [
    [
        (0, 5),
        (1, 25),
        (2, 9),
        (4, 19),
        (6, 11),
        (7, 27),
        (8, 15),
        (10, 24),
        (12, 17),
        (13, 29),
        (14, 21),
        (16, 26),
        (18, 23),
        (20, 30),
        (22, 28),
    ],
    [
        (0, 5),
        (1, 26),
        (2, 9),
        (4, 19),
        (6, 11),
        (7, 24),
        (8, 15),
        (10, 27),
        (12, 17),
        (13, 28),
        (14, 21),
        (16, 25),
        (18, 23),
        (20, 30),
        (22, 29),
    ],
]


def read_cell():
    for rev, wires in enumerate(read_wires):
        for y in (0, 1):
            # y = 1 means edge (0, 1) is kept and the wrap is omitted.
            edges = wires + [(i, i + 1) for i in range(1 - y, 23, 2)]
            target = [(3, 30)] + signal(24, y)
            ports = [3, *range(24, 31)]
            if not y:
                edges += [(32, 0), (23, 31)]
                target.append((31, 32))
                ports += [31, 32]
            assert trace(range(33 - 2 * y), edges, ports) == (normal(target), 0)
        first, second = (29, 24) if rev else (24, 29)
        for k in range(1, 24, 2):

            def h(i):
                return 31 if i == k else i

            edges = rename(wires, h)
            edges += [(i, i + 1) for i in range(23) if (i if i < k else i - k) % 2 == 0]
            edges += [(23, h(3)), (30, first), (second, 31), (25, 26), (27, 28)]
            # The circuit avoiding sentinel 31 gives a nonconstant cut.
            assert trace(range(32), edges) == ([], 2)
    print("Read cells: both orders, both phases and every odd hole OK")


def clock_layers():
    """Verify the local clock conditions and all three left-hand paths."""
    for j in (1, 2):
        for before, after in bits(2):
            colors = ([j % 2] if before else []) + ([(j + 1) % 2] if after else [])
            if before ^ after:
                colors.append(2)
            assert len(colors) in (0, 2) and len(colors) == len(set(colors))

    for a, t in ((1, 0), (0, 1), (1, 1)):
        expected = {0, 1, 2} - {2 if not t else 1 if not a else 0}
        for leaf in (False, True) if not t else (False,):
            ports, edges = [], []
            for x, y in bits(2):
                value = (x, y)
                p = a and not y
                gate = a or not x
                selected = gate and (p ^ (t and not x))
                filters = (
                    gate
                    and (t or not y)
                    and not (x and y)
                    and not (a and t and not x and not y)
                )
                assert filters == selected == (x + 2 * y in expected)
                assert (p ^ selected) == (gate and t and not x)
                live = selected and not (leaf and x)
                assert (selected ^ live) == (leaf and value == (1, 0))
                if p:
                    edges.append(((1, value), (2, value)))
                    if not x:
                        edges.append(((1, value), (1, (1, y))))
                if p ^ selected and not y:
                    edges.append(((2, value), (2, (x, 1))))
                if selected:
                    edges.append(((2, value), (3, value)))
                    ports.append((3, value))
            vertices = {v for e in edges for v in e}
            assert len(ports) == 2
            assert trace(vertices, edges, ports) == (normal([ports]), 0)
    print("Clock: both direction orders, three option pairs and leaf mark OK")


if __name__ == "__main__":
    clock_layers()
    ordinary()
    storage()
    selector()
    chord()
    read_cell()
