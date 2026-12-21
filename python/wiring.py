"""Wire splicing, command visits, and streaming tour verification."""

from array import array
from dataclasses import dataclass

from records import neg, require


def pair(w, a, b):
    assert a != b and w[a] == w[b] == -1
    w[a], w[b] = b, a


def trace(head, pairs, commands):
    """Compute the terminal state and the inverse word with the same pivot."""
    m = {a: b for i, j in pairs for a, b in ((i, j), (j, i))}
    inv = []
    for a, b in commands:
        assert m[a] == b and a != head and b != head, (
            a,
            b,
            m.get(a),
            len(inv),
            commands[max(0, len(inv) - 5) : len(inv) + 3],
        )
        x = m[head]
        inv.append((x, b))
        m[head], m[a], m[x], m[b] = a, head, b, x
    return {(i, j) for i, j in m.items() if i < j}, inv[::-1]


@dataclass
class Shape:
    size: int
    slots: list
    fixed: list
    begin: list
    center: tuple
    finish: list
    back: list
    post: list
    special: int


class Visits:
    def as_op(self, op, target):
        if op[0] == "select":
            return op
        _, a, b, w = op
        if target is not None:
            assert w is True
            return ("select", False, a, neg(b), target)
        return ("select", True, a, neg(b), w)

    def block(self, block):
        off = len(self.m) - 2
        self.m.extend(i ^ 1 for i in range(off + 2, off + block.size + 2))
        for a, b in block.fixed:
            self.fixed.append(a + off)
            self.fixed.append(b + off)
        for x, t in block.slots:
            self.slots[x].append(t + off)
        return off, block

    def step(self, a, b):
        m = self.m
        assert m[a] == b and a and b
        if not self.moves:
            self.first_b = b
        self.moves.append(a)
        x = m[0]
        m[0], m[a], m[x], m[b] = a, 0, b, x

    def visit(self, entry, word, event=None):
        off, block = entry
        hi = off + block.size
        b, f = self.m[off], self.m[hi]
        self.step(hi, f)
        self.step(b, off)
        if event is not None:
            v = 2 * len(self.moves) + 1
            if event.target:
                assert event.target not in self.hidden
                self.hidden[event.target] = (v, off, block, event.main[0])
            else:
                self.public[v] = "public"
        for a, c in word:
            self.step(off + a, off + c)
        self.step(hi, off)
        self.step(1, f)

    def initial(self):
        yield from ((i, j) for i, j in enumerate(self.prefix) if i < j)


@dataclass
class Graph:
    s: int
    hub: int
    children: list
    special: dict
    ports: array
    public: dict

    @property
    def order(self):
        return self.hub + len(self.ports)

    @property
    def size(self):
        return (3 * (self.order - 1) + len(self.ports)) // 2

    def tour(self, marked, first, second=None):
        yield from self.path(first)
        if not marked:
            for u in self.path(first if second is None else second, reverse=True):
                yield self.order + u

    def check(self, marked, vertices):
        """Check the graph and tour and return the raw decoded settings.

        This also accepts an externally supplied tour, with arbitrary
        starting vertex and traversal direction.
        """
        copies = 1 if marked else 2
        n = self.order * copies
        # Each regular edge can be named by one endpoint and a class.
        # Use bits 0,1,2 for edges, 3 for visited and the upper nibble for
        # the degree. Nonconsecutive internal edges are rare and explicit.
        flags = bytearray(n)
        irregular = set()
        h, order = self.hub, self.order

        def include(x, y):
            if x > y:
                x, y = y, x
            base = order if x >= order else 0
            hub = h + base
            if y >= base + order or y <= hub:
                if y == x + 1 and y < hub:
                    flags[x] |= 1
                else:
                    irregular.add((x, y))
            elif x < hub:
                if self.ports[y - hub] != x - base:
                    raise ValueError("tour uses a nonexistent leg")
                flags[y] |= 1
            elif x == hub:
                flags[y] |= 2
            else:
                if y != x + 1 or (x - hub) % 2 == 0:
                    raise ValueError("tour uses an invalid subdivision pair")
                flags[y] |= 4

        first = prev = -1
        count = 0
        for u in vertices:
            if not 0 <= u < n or flags[u] & 8:
                raise ValueError("tour repeats a vertex or uses a bad index")
            flags[u] |= 8
            if count:
                include(prev, u)
            else:
                first = u
            prev = u
            count += 1
        require(count == n, "missing vertices in tour")
        include(prev, first)

        # Match *all* named tour edges against the actual graph stream.
        # Every regular name is unique in this graph. Nonconsecutive
        # internal edges and the cut retain their full endpoint names.
        hubs = {h + i * order: 0 for i in range(copies)}
        used, cubic = 0, 0
        prev = (-1, -1)
        for count, edge in enumerate(self.edges(marked), 1):
            u, v = edge
            if not (prev < edge and 0 <= u < v < n):
                raise ValueError("edges repeated, unsorted or out of range")
            prev = edge
            if u in hubs:
                hubs[u] += 1
            else:
                flags[u] += 16
                cubic += 48 <= flags[u] < 64
            if v in hubs:
                hubs[v] += 1
            else:
                flags[v] += 16
                cubic += 48 <= flags[v] < 64
            base = order if u >= order else 0
            hub = h + base
            if v >= base + order or v <= hub:
                if v == u + 1 and v < hub:
                    used += flags[u] & 1
                else:
                    used += edge in irregular
            elif u < hub:
                used += flags[v] & 1
            elif u == hub:
                used += (flags[v] >> 1) & 1
            else:
                used += (flags[v] >> 2) & 1
        require(count == self.size * copies, "edge count mismatch")
        # All reached degree three. The edge total and exact hub degrees
        # leave no incidences for a fourth neighbor at a nonhub.
        require(cubic == n - copies, "nonhub degree mismatch")
        require(
            all(d == len(self.ports) and d % 2 for d in hubs.values()),
            "hub degree mismatch",
        )
        require(used == n, "tour contains a nonedge")
        if marked:
            require((self.s, h) in irregular, "missing marked edge")
        else:
            require(
                all((u, u + order) in irregular for u in (h, self.s)),
                "missing cut edge",
            )
        result = []
        for base in range(0, n, order):
            labels = [
                label
                for v, label in self.public.items()
                if flags[base + h + self.ports.index(v)] & 2
            ]
            require(len(labels) == 1, "expected one public exit")
            data = [0] * len(self.children)
            for x, root, start, stop in self.children:
                # Every ring is now labeled in cyclic order, including y.
                data[x - 1] = flags[base + start] & 1
            result.append((labels[0], tuple(data)))
        return result
