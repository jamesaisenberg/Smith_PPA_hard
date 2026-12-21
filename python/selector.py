"""Shorter visits. Check all masks, terminal mates and open exteriors."""

from array import array
from collections import defaultdict
from dataclasses import replace
from functools import lru_cache
from itertools import product

import tables as ref
import wiring as c
from records import Event, write
from ring_checks import exterior, pairs, signal, trace

B = [(8, 9), (12, 13), (14, 15), (22, 23), (8, 13), (20, 21), (2, 3), (10, 11), (9, 1)]
I = [(16, 17), (3, 20)]
J = [(4, 5), (16, 17), (5, 9), (20, 3), (9, 16), (4, 17)]
CENTER = (4, 5)


@lru_cache(None)
def template():
    old, back = c.trace(0, ref.pairs(26), B + I + [CENTER])
    new, finish = c.trace(0, ref.pairs(26), B + J)
    assert old == new
    return c.Shape(26, [], [(25, 26)], B + I, CENTER, finish, back, B + J, 19)


class ShortRoutes(c.Visits):
    def __init__(self, p):
        self.controls = {}
        self.negative = set()
        self.m = array("i", [1, 0, 3, 2])
        self.fixed = array("I", [1, 2])
        self.slots = defaultdict(lambda: array("I"))
        self.hidden, self.public = {}, {}
        self.moves = array("I")
        ops, states = {}, {}

        def alloc(op, *, choice=None):
            op = self.as_op(op, choice)
            entry = self.block(self.plan(op, choice))
            ops[entry[0]] = op
            return entry

        def test(literal, value):
            return alloc(write(True, value, literal))

        def old(e):
            off, b = e
            assert off not in states
            self.visit(e, b.begin)
            states[off] = False

        def enable(e):
            off, b = e
            assert off not in states
            self.visit(e, b.post)
            states[off] = True

        def disable(e):
            off, b = e
            assert states.pop(off) is True
            self.visit(e, b.finish)

        def center(e, target, rev=False):
            off, b = e
            assert states[off] == rev
            # Verify the active-target hypothesis, including reads hidden by constants.
            if target:
                for u in states:
                    reads = [abs(lit) for lit in ops[u][1:] if type(lit) != bool]
                    if u != off or b.special == 0:
                        assert target not in reads
                    else:
                        assert reads.count(target) == 1 and ops[u][-1] == target
            self.visit(
                e, [b.back[0] if rev else b.center], Event(target, [], ops[off], rev)
            )
            states[off] = not rev

        select = alloc(("select", p.A, p.T, p.x, p.y))
        choose_x = alloc(write(p.A, -p.y, True), choice=p.x)
        left = test(p.lv, True)
        choose_c = alloc(write(p.rv, True, True), choice=1)
        public = alloc(write(p.D, p.x, False))
        main = {op[3]: alloc(op) for op in p.F + p.G}
        zero = {op[3]: test(op[3], False) for op in p.F + p.G}
        self.end = len(self.m) - 1
        self.fixed.extend([self.end, 0])

        # Initialize the path with a false x-choice, the left checks, and Z_F.
        old(choose_x)
        enable(left)
        for op in p.lg:
            enable(main[op[3]])
        for op in p.F:
            enable(zero[op[3]])
        self.prefix = array("I", self.m)
        self.moves = array("I")

        center(choose_x, p.x)
        old(select)
        disable(choose_x)
        center(select, p.y)
        old(public)
        center(public, 0)
        for _, a, b, w in p.F:
            old(main[w])
            disable(zero[w])
            center(main[w], w)

        # Both sides use the same gate equations. Exchange only the other checks.
        enable(choose_c)
        for op in p.lf:
            enable(main[op[3]])
        for op in p.rf:
            disable(main[op[3]])
        for e in [select, public, left]:
            disable(e)

        for _, a, b, w in reversed(p.G):
            center(main[w], w, rev=True)
            enable(zero[w])
            self.visit(main[w], main[w][1].back[1:])
            assert states.pop(main[w][0]) is False
        center(choose_c, 1, rev=True)
        assert set(self.hidden) == set(p.coords)
        assert self.m[0] == self.moves[-1] == 1
        self.hidden = {i: self.hidden[i] for i in p.coords}
        assert all(self.slots[i] for i in p.coords)
        self.check_counts(p)
        self.read_counts = (
            sum(len(v) for v in self.slots.values()),
            len(self.slots[p.y]) - 1,
        )
        del self.m

    def plan(self, op, choice):
        self.controls[len(self.m) - 2] = op[1]
        _, a, t, x, y = op
        slots, fixed = [], [(25, 26)]
        off = len(self.m) - 2
        for i, literal in enumerate([t, x, a, y]):
            start = 6 * i + 1
            if type(literal) is bool:
                fixed += signal(start, int(literal))
            else:
                slots.append((abs(literal), start))
                if literal < 0:
                    self.negative.add(off + start)
        return replace(template(), slots=slots, fixed=fixed)

    def check_counts(self, p):
        assert self.end + 1 == 4 + 26 * (2 * p.width - 1)
        assert list(self.public) == [123]  # assembly shifts by one
        assert len(self.moves) == 39 * p.width + 95 * (2 * p.n) + 47


def check_products():
    # The two products in the selector use identical six-terminal gates.
    terminals = [3, 4, 5, 8, 9, 12]
    fixed = [(1, 10), (2, 11), (6, 7)]

    def output(bit):
        return pairs((terminals[i], terminals[j]) for i, j in signal(0, bit))

    for a, b in product(range(2), repeat=2):
        gate = signal(1, a) + signal(7, b) + fixed
        assert trace(gate, terminals) == (output(a * (1 - b)), 0)
    bridges = [(8, 21), (9, 17), (12, 15), (16, 20)]
    common = fixed + [(12 + i, 12 + j) for i, j in fixed] + bridges + ref.pairs(26)[12:]
    old, new, third = ref.rows(26, B + I, CENTER, B + J)
    ends = [[(0, 3), (4, 5)], [(0, 4), (3, 5)], [(0, 5), (3, 4)]]
    assert [pairs(m) for m in (old[-1], new[-1], third)] == [
        pairs(common + e) for e in ends
    ]
    for f, g in product(range(2), repeat=2):
        open_gate = (
            bridges + [(0, 24)] + output(f) + [(i + 12, j + 12) for i, j in output(g)]
        )
        assert trace(open_gate, [0, 3, 4, 5]) == (
            ends[[[2, 2], [0, 1]][f][g]],
            int(f == g == 0),
        )
    print("Two identical product gates and all four joined outcomes verified")


def check():
    check_products()
    old, new, third = ref.rows(26, B + I, CENTER, B + J)
    full = old + new + [third]
    assert all(set(ref.pairs(26)[12:]) <= set(pairs(s)) for s in full)
    masks = [0] * len(full)
    ports = [0, 5, 19, 22, 23, 20, 21, 24]
    for a, t, x in product(range(2), repeat=3):
        d = [(0, 25)] + signal(1, t) + signal(7, x) + signal(13, a)
        for y in range(2):

            def passes(s):
                return trace(s + d + signal(19, y)) == ([], 1)

            ref.check(
                (old, new, third), passes, a * (1 - y), a * (1 - y) ^ (t * (1 - x))
            )
            for j, s in enumerate(full):
                masks[j] |= int(passes(s)) << (8 * a + 4 * t + 2 * x + y)
        opened = pairs(third)
        opened.remove((0, 5))
        paths, loops = trace(opened + d, ports)
        if t and not x:
            assert not loops and paths == pairs(
                [(0, 24)]
                + [(ports[u], ports[v]) for u, v in exterior(a, 0) if 1 <= u <= 6]
            )
        else:
            assert loops
    assert masks == [0xFFFF] * 11 + [0x5500] + [0xFFFF] * 11 + [0x7530] * 3 + [
        0xEFFF,
        0x6530,
        0x3030,
    ]
    print("Selector verified, all 16 inputs and all open exteriors")
    print("Masks", " ".join(f"{v:04X}" for v in masks))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    check()
