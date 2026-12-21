"""Trace terminal pairings, passive phases, and active holes."""

from itertools import product


def pairs(edges):
    return sorted(tuple(sorted(edge)) for edge in edges)


def trace(edges, ends=()):
    """Pair the ends and count cycles, retaining parallel edge occurrences."""
    adj = {}
    for i, (u, v) in enumerate(edges):
        adj.setdefault(u, []).append((v, i))
        adj.setdefault(v, []).append((u, i))
    ends = set(ends)
    assert ends <= adj.keys()
    assert all(len(a) == 2 - (v in ends) for v, a in adj.items())
    used = set()

    def walk(v):
        while True:
            for u, i in adj[v]:
                if i not in used:
                    used.add(i)
                    v = u
                    break
            else:
                return v

    paths = []
    for v in sorted(ends):
        if adj[v][0][1] not in used:
            paths.append((v, walk(v)))
    loops = 0
    for v in adj:
        if any(i not in used for _, i in adj[v]):
            assert walk(v) == v
            loops += 1
    return pairs(paths), loops


def signal(start, bit):
    return [(start + i, start + (i + 1 + 2 * bit) % 6) for i in (0, 2, 4)]


def exterior(A, k):
    out = [(1, 2), (3, 5), (4, 6)] if A else [(1, 5), (2, 6), (3, 4)]
    out += signal(7, A)
    last = 13
    for i in range(k):
        t = 14 + 6 * i
        out += [(last, t + 5), (t + 1, t + 2), (t + 3, t + 4)]
        last = t
    return out + [(last, 0)]


def target(y, k):
    out = [(0, 1), (8, 9), (10, 11), (12, 13)] + signal(2, 1 - y)
    for i in range(k):
        out += signal(14 + 6 * i, y)
    return pairs(out)


def physical(order, tips, wires, k):
    """Use the degree equation, trying both statuses of the wrap and the chord."""
    n, m = len(order), 14 + 6 * k
    start = order[0]
    assert sorted([*tips, start] + [v for e in wires for v in e]) == list(
        range(1 - m, n)
    )
    passive, active = {}, {}
    for j in order:
        if j in tips:
            continue
        for skip, wrap in product((0, 1), repeat=2):
            edges = [] if skip else [tips]
            prev = wrap
            for i, v in enumerate(order):
                prev = (
                    1
                    - prev
                    - int(skip and v in tips)
                    - int(j != start and v in (start, j))
                )
                if prev not in (0, 1):
                    break
                if i == 0:
                    y = 1 - prev
                if not prev:
                    edges.append((v, order[(i + 1) % n]))
            else:
                if prev != wrap:
                    continue
                entry = -m
                if j == start:
                    edges += list(wires) + [(start, entry)]
                else:
                    edges += [tuple(entry if v == j else v for v in e) for e in wires]
                ends, loops = trace(edges, range(-m, 0))

                def label(v):
                    return 0 if v == entry else -v

                M = pairs((label(u), label(v)) for u, v in ends)
                if j == start:
                    assert not loops and not skip and y not in passive
                    passive[y] = M
                else:
                    assert j not in active
                    counts = [trace(M + exterior(A, k))[1] + loops for A in (0, 1)]
                    assert min(counts) > 1
                    active[j] = counts
    assert len(passive) == 2 and len(active) == n // 2 + 1
    return passive, active
