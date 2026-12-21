"""Odd-path root for the SMITH compiler. Run from any directory with Python 3.10+."""

from array import array
from itertools import product

import wiring as c
from joint import TIPS


def emit(w, base, initial, root, h):
    """The m-command tape occupies the physical positions 1,...,2*m+1.

    The packed assembler reserves 0 as a root entry. During assembly,
    the temporary socket 2*m+1 represents path position 1.
    """
    assert base == 0
    m = len(root.moves)

    def contact(u):
        return 2 * m + 1 if u == 0 else h + u

    for u, v in initial:
        c.pair(w, contact(u), contact(v))
    for i, label in enumerate(root.moves):
        u = contact(label)
        v = w[u]
        assert v >= 0 and w[v] == u
        w[u] = w[v] = -1
        c.pair(w, v, 2 * i + 1)
        c.pair(w, 2 * i + 2, u)


class PathGraph(c.Graph):
    """Replace the root by 0--...--T with a return wire and the pivot at T."""

    @classmethod
    def convert(cls, model):
        T = model.s

        def physical(u):
            # T was the temporary exterior. It remains T on the path.
            return 1 if u == T - 1 else u + 1 if u < T else u

        assert model.ports[0] == T
        ports = array("I", [0, 0, T])
        ports.extend(physical(u) for u in model.ports[1:])
        children = [(i, j + 1, start, stop) for i, j, start, stop in model.children]
        graph = cls(
            0,
            model.hub,
            children,
            model.special,
            ports,
            {j + 1: label for j, label in model.public.items()},
        )
        graph.end = T
        return graph

    def segments(self):
        # At most two wire contacts per core position.
        legs = array("I", [0]) * self.hub
        second = {}
        for i in range(1, len(self.ports)):
            v = self.ports[i]
            assert v <= self.hub - 1
            if legs[v]:
                assert v == self.end and v not in second
                second[v] = self.hub + i
            else:
                legs[v] = self.hub + i
        assert len(second) == 1
        return legs, second

    def edges(self, marked=True):
        legs, second = self.segments()
        extra = {}
        for bit, j, start, stop in self.children:
            extra[j] = start
            assert len(self.special[start]) == stop - start
            assert all(v == start + i for i, v in enumerate(self.special[start]))
            extra[start] = stop - 1
            a, b = TIPS
            extra[start + a] = start + b
        ends = {stop - 1 for _, _, _, stop in self.children}
        ends.add(self.end)
        h, n = self.hub, self.order
        for off in [0] if marked else [0, n]:
            for u in range(h):
                if u not in ends:
                    yield off + u, off + u + 1
                if u in extra:
                    yield off + u, off + extra[u]
                if marked and u == 0:
                    yield 0, h
                if legs[u]:
                    yield off + u, off + legs[u]
                if u in second:
                    yield off + u, off + second[u]
                if not marked and not off and u == 0:
                    yield 0, n
            for i in range(1, len(self.ports)):
                yield off + h, off + h + i
            if not marked and not off:
                yield h, h + n
            for i in range(1, len(self.ports), 2):
                yield off + h + i, off + h + i + 1

    def path(self, event, reverse=False):
        name, assignment = event
        (j,) = (j for j, label in self.public.items() if label == name)
        assert j % 2 == 0 and 0 < j < self.end
        h = self.hub
        adj = array("I", [0]) * self.order

        def add(u, v):
            adj[u] ^= v
            adj[v] ^= u

        for i in range(self.end):
            if i % 2 == int(i < j):
                add(i, i + 1)
        for bit, m, start, stop in self.children:
            add(m, start)
            a, b = TIPS
            add(start + a, start + b)
            for i in range(start + 1 - assignment[bit - 1], stop, 2):
                add(i, i + 1 if i + 1 < stop else start)
        for i in range(1, len(self.ports)):
            v = self.ports[i]
            add(h + i, h if v == j else v)
            if i % 2:
                add(h + i, h + i + 1)
        u, v = 0, h if reverse else 0
        for _ in range(self.order):
            yield v
            u, v = v, adj[v] ^ u
        assert u == (0 if reverse else h) and v == 0


def check(p, names, compiler):
    g = compiler(p)
    assert list(g.public) == [124]
    assert g.end == 2 * (39 * p.width + 95 * 2 * p.n + 47) + 2
    print(
        "bits",
        p.width,
        "vertices",
        g.order * 2,
        "edges",
        g.size * 2,
        "degree",
        len(g.ports),
        flush=True,
    )
    for x in names:
        assert p.decode(g.check(True, g.tour(True, p.endpoint(x)))) == x
    for x, y in product(names, repeat=2):
        assert (
            p.decode(g.check(False, g.tour(False, p.endpoint(x), p.endpoint(y))))
            == x + y
        )
    print(
        len(names), "marked and", len(names) ** 2, "doubled tours verified", flush=True
    )
