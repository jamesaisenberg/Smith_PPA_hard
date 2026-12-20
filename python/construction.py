"""Compile the guarded program to a graph and stream its tours.

The reference notation and coordinates are those of the paper. During
compilation the live path endpoints, wire labels and ring indices are
stored as packed integers. The generated graph need never be stored.
"""

import argparse
import gzip
import json
from array import array
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from records import EXAMPLE, STOP, normalize, one, require, test, write
from tables import (
    chord_wires,
    gate,
    pairs,
    read_wires,
    rename,
    route_a,
    route_b,
    signal,
)

CHORD = 19, 25
DIRECT = [(2, 3), (4, 5), (6, 7), (1, 3)]
REVERSE = [(5, 4), (3, 2), (7, 6), (1, 4)]
CROSSED = [(5, 4), (3, 2), (1, 4), (6, 7), (4, 3), (1, 7)]


def pair(w, a, b):
    assert a != b and w[a] == w[b] == -1
    w[a], w[b] = b, a


def ring_into(w, base, initial, moves, n, dummy=None):
    """The ring wiring recipe with actual vertex numbers and auxiliary labels n+1,..."""
    size = len(moves)
    assert size >= 2 and moves[-1][0] == 1

    def junction(label):
        assert label > 0
        return dummy if label == 1 and dummy is not None else n + label

    for a, b in initial:
        if a == 0 or b == 0:
            assert a + b == 1
        else:
            pair(w, junction(a), junction(b))
    pair(w, base + 2 * size + 1, junction(1))
    pair(w, base + 1, base + 2 * size)
    z = base + 2 * size - 1
    for i, (a, b) in enumerate(moves, 1):
        if i == size:
            break
        if i == 1:
            u, left, right = junction(b), z, base + 2
        else:
            u = z if a == 1 else junction(a)
            left, right = base + 2 * i, base + 2 * i - 1
        v = w[u]
        assert v >= 0 and w[left] == w[right] == -1
        w[u], w[left], w[right], w[v] = left, u, v, right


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


def shape(op):
    # Python's True compares equal to the integer 1. Separate constants
    # before using a cache for signed program literals.
    return make_shape(op[0], tuple((type(t) is bool, t) for t in op[1:]))


@lru_cache(maxsize=4096)
def make_shape(kind, operands):
    args = [v for _, v in operands]
    if kind == "select":
        a, t, x, y = args
        args = t, x, a, y, a
        size, starts = 38, [1, 7, 15, 21, 29]
        fixed = [(13, 14), (27, 28), (35, 36), (37, 38)]
        init = [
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
        pos = [0, 3, 4, 5, 8, 9, 14, 17, 22, 23, 18, 19, 28, 29]
        special = 21
    else:
        size, starts = 24, [1, 7, 15]
        fixed = [(13, 14), (21, 22), (23, 24)]
        init = gate
        pos = [0, 3, 4, 5, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21]
        special = 15 if kind == "write" else 0
    perm = list(range(size))
    slots = []
    for v, i in zip(args, starts, strict=True):
        if type(v) is bool:
            fixed += signal(i, 0)
        else:
            slots.append((abs(v), i))
        if v is True or v < 0:
            perm[i + 1 : i + 5] = [i + 3, i + 4, i + 1, i + 2]
    if kind == "test":
        old = gate + [(4, 5), (16, 17), (5, 3), (18, 19)]
        center = (11, 10)
        new = old + [center]
    elif kind == "stop":
        old, center, new = [], (23, 22), [(23, 22)]
    else:
        old = init + rename(route_b, pos.__getitem__)
        new = init + rename(route_a, pos.__getitem__)
        center = (4, 5)
    old, new, [center] = [
        rename(word, perm.__getitem__) for word in (old, new, [center])
    ]
    end, back = trace(0, pairs(size), old + [center])
    other, finish = trace(0, pairs(size), new)
    assert end == other
    return Shape(size, slots, fixed, old, center, finish, back, new, special)


class Root:
    """Allocate in spatial order, visit in time order and record the centers."""

    def __init__(self, program):
        self.m = array("i", [1, 0, 3, 2])
        self.fixed = array("I", [1, 2])
        self.slots = defaultdict(lambda: array("I"))
        self.hidden, self.public = {}, {}
        self.moves = array("I")
        layout = []

        def allocate(ops):
            return [self.block(shape(op)) for op in ops]

        for e in program.events:
            op, guards = e.main, e.guard
            if op[0] == "select":
                op = write(True, True, program.y)
                guards = [one(program.A)] + guards
            old = list(guards)
            if e.reverse:
                old.append(op)
            elif op[0] == "write":
                old.append(test(*([op[3]] * 3)))
            layout.append([allocate(old), allocate(guards), self.block(shape(op))])
        last = allocate([STOP])
        layout[1][1] = layout[1][1][1:]
        layout[1][2] = self.block(shape(program.events[1].main))
        self.end = len(self.m) - 1
        self.fixed.extend([self.end, 0])
        self.enable(layout[0][0])
        self.prefix = array("I", self.m)
        self.moves = array("I")
        for i, (e, (old, guards, main)) in enumerate(
            zip(program.events, layout, strict=True)
        ):
            block = main[1]
            self.enable(guards)
            self.visit(main, block.post if e.reverse else block.begin)
            self.disable(old)
            self.visit(main, [block.back[0] if e.reverse else block.center], e)
            self.enable(layout[i + 1][0] if i + 1 < len(layout) else last)
            self.visit(main, block.back[1:] if e.reverse else block.finish)
            self.disable(guards)
        assert self.m[0] == self.moves[-1] == 1
        self.hidden = {i: self.hidden[i] for i in program.coords}
        del self.m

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

    def enable(self, blocks):
        for entry in blocks:
            b = entry[1]
            self.visit(entry, b.post)

    def disable(self, blocks):
        for entry in reversed(blocks):
            self.visit(entry, entry[1].finish)

    def initial(self):
        yield from ((i, j) for i, j in enumerate(self.prefix) if i < j)

    def __len__(self):
        return len(self.moves)

    def __getitem__(self, i):
        return self.moves[i], self.first_b


def selector(slots, off, block):
    """Base chord table followed by one 24-position cell per ordinary read."""
    assert off + 21 == slots[-1]
    labels = array(
        "I",
        [0, 1] + [off + i for i in [21, 24, 25, 22, 23, 26, 30, 31, 32, 33, 34, 35]],
    )
    size = 58 + 24 * (len(slots) - 1)
    local = array("i", [-(2**31)]) * (size + 13 + 6 * (len(slots) - 1))

    def old(i):
        return -i if i < 14 else i - 14

    q = None
    for u, v in chord_wires:
        i, j = old(u), old(v)
        if -1 in (i, j):
            q = i + j + 1
        else:
            pair_local(local, i, j)
    assert q is not None
    for j, u in enumerate(reversed(slots[:-1])):
        off_cell = 58 + 24 * j
        pair_local(local, q, off_cell + 3)

        def convert(i):
            return off_cell + i if i < 24 else -(len(labels) + i - 24)

        for a, b in read_wires[1]:
            if b != 30:
                pair_local(local, convert(a), convert(b))
            else:
                q = convert(a)
        labels.extend(range(u, u + 6))
    pair_local(local, q, -1)
    return labels, range(size), local


def pair_local(w, i, j):
    assert i != j and w[i] == w[j] == -(2**31)
    w[i], w[j] = j, i


def ordinary(slots, off, block):
    """Ordinary storage with the local labels packed into consecutive numbers."""
    initial = [(0, 1)]
    moves = []
    for j, u in enumerate(slots):
        h = 2 + 6 * j
        initial.extend([(h, h + 1), (h + 2, h + 3), (h + 4, h + 5)])
        profile = (
            CROSSED if u == off + block.special else REVERSE if u <= off else DIRECT
        )
        ids = [0, 1, *range(h, h + 6)]
        moves.extend((ids[i], ids[k]) for i, k in profile)
    size = 2 * len(moves) + 2
    w = array("i", [-1]) * (size + 2 + 6 * len(slots))
    ring_into(w, 0, initial, moves, size)
    return w


def compile_packed(events):
    root = Root(events)
    s = 2 * len(root) + 2
    h = s + 1
    children = []
    for x, (v, off, b, kind) in root.hidden.items():
        count = len(root.slots[x])
        size = (
            58 + 24 * (count - 1)
            if kind == "select"
            else 8 * count + 2 + 4 * bool(b.special)
        )
        children.append((x, v, h, h + size))
        h += size
    assert h + root.end < 2**31
    w = array("i", [-1]) * (h + root.end + 1)
    ring_into(w, 0, root.initial(), root, h)
    del root.moves
    # Remove the three untouched root pairs before splicing any wires.
    # One goes into the fixed spacer, two are dormant A caps.
    for v, off, b, kind in root.hidden.values():
        if kind == "select":
            hi = h + off + b.size - 2
            for a in range(hi - 6, hi, 2):
                assert w[a] == a + 1 and w[a + 1] == a
                w[a] = w[a + 1] = -1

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

    it = iter(root.fixed)
    for a, b in zip(it, it):
        join(h + a if a else s, h + b if b else s)
    del root.fixed
    special_orders = {}
    for x, v, start, stop in children:
        _, off, b, kind = root.hidden[x]
        slots = root.slots.pop(x)
        size = stop - start
        if kind == "select":
            labels, order, local = selector(slots, off, b)
            assert len(order) == size
            special_orders[start] = array("I", (start + u for u in order))

            def resolve(u):
                if u >= 0:
                    return start + u
                return v if u == -1 else h + labels[-u]

            for i, j in enumerate(local):
                if i >= size:
                    i -= len(local)
                if i < j:
                    join(resolve(i), resolve(j))
            del order, labels, local
        else:
            local = ordinary(slots, off, b)
            assert size == len(local) - 2 - 6 * len(slots)

            def resolve(u):
                if u < size:
                    return start + u
                if u == size + 1:
                    return v
                j, r = divmod(u - size - 2, 6)
                return h + slots[j] + r

            for i, j in enumerate(local):
                if i < j:
                    join(resolve(i), resolve(j))
            del local
    assert w.count(-2) == root.end + len(children)
    ports = array("I", (s, s, w[s]))
    for i in range(h):
        j = w[i]
        if i < j and i != s and j != s:
            assert j < h and w[j] == i
            ports.extend((i, j))
    assert len(ports) == h - 2 * len(children) - 2 * len(special_orders)
    return Graph(s, h, children, special_orders, ports, root.public)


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

    def rings(self):
        yield range(self.s)
        for x, v, start, stop in self.children:
            yield self.special.get(start, range(start, stop))

    def edges(self, marked=True):
        """Emit the actual graph in strictly increasing lexicographic order."""
        h, s, n = self.hub, self.s, self.order
        leg = array("I", [0]) * h
        for i in range(1, len(self.ports)):
            u = self.ports[i]
            assert not leg[u]
            leg[u] = h + i
        extras = {0: [s]}
        skip = set()
        for x, v, start, stop in self.children:
            extras[v] = [start]
            if start in self.special:
                order = self.special[start]
                # Retain the cyclic order even if vertex labels change.
                for i, u in enumerate(order):
                    a, b = sorted((u, order[i - 1]))
                    if b != a + 1:
                        extras.setdefault(a, []).append(b)
                    if order[i - 1] != u + 1 and order[(i + 1) % len(order)] != u + 1:
                        skip.add(u)
                a, b = CHORD
                extras.setdefault(start + a, []).append(start + b)
            else:
                extras[start] = [stop - 1]
                skip.add(stop - 1)
        extras[0].insert(0, s - 1)
        skip.add(s - 1)
        for ends in extras.values():
            ends.sort()
        for base in [0] if marked else [0, n]:
            for u in range(s):
                if u not in skip:
                    yield base + u, base + u + 1
                if u in extras:
                    for v in extras[u]:
                        yield base + u, base + v
                if leg[u]:
                    yield base + u, base + leg[u]
            if marked:
                yield s, h
            yield base + s, base + leg[s]
            if not marked and not base:
                yield s, s + n
            for u in range(s + 1, h):
                if u not in skip:
                    yield base + u, base + u + 1
                if u in extras:
                    for v in extras[u]:
                        yield base + u, base + v
                if leg[u]:
                    yield base + u, base + leg[u]
            for i in range(1, len(self.ports)):
                yield base + h, base + h + i
            if not marked and not base:
                yield h, h + n
            for i in range(1, len(self.ports), 2):
                yield base + h + i, base + h + i + 1

    def path(self, event, reverse=False):
        """Stream the s-to-hub path or its reverse. Deleting a marked edge
        is exactly the path needed in one half of the two-copy instance.
        """
        name, assignment = event
        (v,) = (j for j, label in self.public.items() if label == name)
        h = self.hub
        assert v % 2 and len(assignment) == len(self.children)
        # Only internal vertices need a stored XOR. Fresh subdivision
        # vertices have one partner and one owner, except at the exit.
        xor = array("I", [0]) * h
        for i in range(0, v, 2):
            xor[i] ^= i + 1
            xor[i + 1] ^= i
        for i in range(v, self.s, 2):
            j = (i + 1) % self.s
            xor[i] ^= j
            xor[j] ^= i
        for x, root, start, stop in self.children:
            xor[root] ^= start
            xor[start] ^= root
            if start in self.special:
                a, b = start + CHORD[0], start + CHORD[1]
                xor[a] ^= b
                xor[b] ^= a
            order = self.special.get(start, range(start, stop))
            for i in range(1 - assignment[x - 1], len(order), 2):
                a, b = order[i], order[(i + 1) % len(order)]
                xor[a] ^= b
                xor[b] ^= a
        hole = self.ports.index(v)
        for i in range(1, len(self.ports)):
            if i != hole:
                xor[self.ports[i]] ^= h + i
        previous, u = 0, h if reverse else self.s
        last = self.s if reverse else h
        for k in range(self.order):
            yield u
            if u < h:
                previous, u = u, xor[u] ^ previous
            elif u == h:
                previous, u = u, h + hole
            else:
                i = u - h
                owner = h if i == hole else self.ports[i]
                mate = u + 1 if i % 2 else u - 1
                previous, u = u, owner ^ mate ^ previous
        assert previous == last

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


def text_file(path, mode):
    if str(path).endswith(".gz"):
        return gzip.open(path, mode + "t", encoding="ascii", compresslevel=2)
    return open(path, mode, encoding="ascii")


def write_tour(path, size, vertices):
    with text_file(path, "x") as f:
        f.write(f"{size}\n")
        for i, v in enumerate(vertices, 1):
            f.write(f"{v}\n")
        require(i == size, "tour length mismatch")


def summary(model):
    return {
        "root_commands": model.s // 2 - 1,
        "storage_children": len(model.children),
        "chorded_child_vertices": [len(o) for o in model.special.values()],
        "hub_degree": len(model.ports),
        "marked_edge": [model.s, model.hub],
        "marked_vertices": model.order,
        "marked_edges": model.size,
        "ordinary_vertices": 2 * model.order,
        "ordinary_edges": 2 * model.size,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input",
        nargs="?",
        type=Path,
        help="JSON neighbor circuits with zero as the distinguished name",
    )
    parser.add_argument(
        "--variant", choices=["marked", "ordinary", "both"], default="both"
    )
    parser.add_argument(
        "--example-leaf",
        help="optional known second leaf for a round-trip demonstration",
    )
    parser.add_argument(
        "--candidate", type=Path, help="check an external cycle, as a text vertex list"
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="compile the wiring but skip tour checks",
    )
    parser.add_argument(
        "--write-dir",
        type=Path,
        help="optional export to a new directory (potentially very large)",
    )
    opts = parser.parse_args()
    try:
        spec = json.loads(opts.input.read_text()) if opts.input else EXAMPLE
        records, solved = normalize(spec)
        given = "0" * records.n
        first = records.endpoint(given)
        alternate = opts.example_leaf
        if alternate is None and not opts.input and not opts.candidate:
            alternate = "1"
        second = None
        if alternate:
            require(alternate != given, "please specify another leaf")
            second = records.endpoint(alternate)
        if opts.candidate or opts.write_dir:
            require(
                opts.variant != "both",
                "choose one variant for candidate checking or export",
            )
            require(not opts.summary_only, "summary only skips export and verification")
        model = compile_packed(records)
        info = summary(model)
        info["trivial_answer"] = solved
        print(json.dumps(info, indent=2), flush=True)
        if opts.summary_only:
            return
        for marked in (
            [True, False] if opts.variant == "both" else [opts.variant == "marked"]
        ):
            variant = "marked" if marked else "ordinary"
            k = 1 if marked else 2
            known = model.check(marked, model.tour(marked, first))
            names = records.decode(known)
            require(names == [given] * k, "supplied tour decodes incorrectly")
            print(variant, "verified given", names, flush=True)
            if second:
                alt = model.tour(marked, second if marked else first, second)
                names = records.decode(model.check(marked, alt), given)
                require(
                    names == [given] * (k - 1) + [alternate],
                    "alternative decodes incorrectly",
                )
                print(
                    variant,
                    "verified example",
                    names,
                    "source answer",
                    solved if solved is not None else alternate,
                    flush=True,
                )
            if opts.candidate:
                with text_file(opts.candidate, "r") as f:
                    require(
                        int(f.readline(64)) == model.order * k, "incorrect tour size"
                    )
                    names = records.decode(model.check(marked, map(int, f)), given)
                print(
                    variant,
                    "verified alternative",
                    names,
                    "source answer",
                    solved
                    if solved is not None
                    else next(u for u in names if u != given),
                )
            if opts.write_dir:
                folder = opts.write_dir
                folder.mkdir(parents=True, exist_ok=False)
                (folder / "input.json").write_text(json.dumps(spec, indent=2) + "\n")
                (folder / "summary.json").write_text(
                    json.dumps(dict(info, variant=variant), indent=2) + "\n"
                )
                with text_file(folder / "graph.txt.gz", "x") as f:
                    f.write(f"{model.order * k} {model.size * k}\n")
                    for u, v in model.edges(marked):
                        f.write(f"{u} {v}\n")
                write_tour(
                    folder / "given.txt.gz", model.order * k, model.tour(marked, first)
                )
                if second:
                    write_tour(
                        folder / "alternative.txt.gz",
                        model.order * k,
                        model.tour(marked, second if marked else first, second),
                    )
    except (KeyError, TypeError, ValueError, OSError, EOFError, OverflowError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
