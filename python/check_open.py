"""Compare open third pairings with the predicted child exteriors on actual trajectories.
Used by check_compact.py with the 26-contact routes and the actual contact order.
"""

import tables
import wiring as c
from compact_graph import contacts
from records import lit


def cases(program, nodes, k):
    L, (_, a, t, *_) = program.left.evaluate(
        tuple(map(int, nodes[k + k % 2]["record"]))
    )
    R, _ = program.right.evaluate(tuple(map(int, nodes[k + 1 - k % 2]["record"])))
    L += (a, t)
    before = L + R[:1] + (0,) * (len(R) - 1)
    cases = {program.x: before, program.y: before}
    assert (a and not R[1]) ^ (t and not R[0])
    out = list(L + R[:2] + (0,) * (len(R) - 2))
    for _, u, v, w in program.F:
        assert not out[w - 1]
        cases[w] = tuple(out)
        out[w - 1] = int(lit(out, u) and lit(out, v))
    assert tuple(out) == L + R
    for _, u, v, w in reversed(program.G):
        assert out[w - 1] == int(lit(out, u) and lit(out, v))
        cases[w] = tuple(out)
        out[w - 1] = 0
    cases[1] = tuple(out)
    return cases


def trace(program, data, terminals):
    # Alternate the two matching colors starting at unpaired ends.
    assert all(data[i] >= 0 or program[i] >= 0 for i in range(len(program)))
    assert len(set(terminals)) == len(terminals)
    term = {v: i for i, v in enumerate(terminals)}
    count = 0
    pairs = []
    for k, u in enumerate(terminals):
        assert (program[u] < 0) != (data[u] < 0)
        first, second = (data, program) if program[u] < 0 else (program, data)
        n = 1
        while True:
            y = first[u]
            if y < 0:
                break
            n += 1
            u = y
            first, second = second, first
        if k < term[u]:
            pairs.append((k, term[u]))
            count += n
    assert 2 * len(pairs) == len(terminals)
    return pairs, count < len(program)


from selector import ShortRoutes


class CheckOpen(ShortRoutes):
    def __init__(self, p, cases):
        self.Y = p.y
        self.cases = cases
        self.checked = self.passed = self.failed = 0
        self.target = None
        super().__init__(p)
        assert self.checked == p.width * len(self.cases)
        print(
            "Open center tests",
            self.checked,
            "matched exteriors",
            self.passed,
            "detached cycles",
            self.failed,
            flush=True,
        )

    def visit(self, entry, word, event=None):
        if event and event.target:
            self.target = (entry, event, len(self.moves) + 2)
        super().visit(entry, word, event)
        self.target = None

    def step(self, a, b):
        if self.target and len(self.moves) == self.target[-1]:
            for case in self.cases:
                self.verify(a, b, case)
        super().step(a, b)

    def verify(self, a, b, case):
        (off, block), event, _ = self.target
        k = event.target
        tape = case[k]
        m = list(self.m)
        d = m[0]
        assert m[a] == b
        m[0], m[b], m[d], m[a] = -1, -1, a, d
        taps = []
        if k == self.Y:
            assert off == 2
            taps = [off + 26 + i for i in range(2, 6)]
        for i in taps[::2]:
            assert m[i] == i + 1
            m[i], m[i + 1] = -1, -1
        data = [-1] * len(m)
        it = iter(self.fixed)
        for x, y in zip(it, it):
            c.pair(data, x, y)
        for name, starts in self.slots.items():
            if k != name:
                for start in starts:
                    for u, v in tables.signal(
                        start, tape[name - 1] ^ (start in self.negative)
                    ):
                        c.pair(data, u, v)
        labels = contacts(self, self.slots[k], off)
        terms = [0, b] + labels[2:8] + taps + labels[14:]
        paths, loops = trace(m, data, terms)
        _, A, T, x, y = event.main
        assert y == k
        active = lit(tape, T) and not lit(tape, x)
        assert loops != active, (k, event.main, loops, active)
        self.checked += 1
        if loops:
            self.failed += 1
            return
        self.passed += 1
        # Contract the unused pairs of the abstract 14-terminal exterior.
        flag = lit(tape, A)
        expected = [(1, 2), (3, 5), (4, 6)] if flag else [(1, 5), (2, 6), (3, 4)]
        tail = 7
        if taps:
            expected += [(7, 10), (8, 11)] if flag else [(7, 8), (9, 10)]
            tail = 9 if flag else 11
        for i in range(8 + len(taps), len(terms), 6):
            expected.extend([(tail, i + 5), (i + 1, i + 2), (i + 3, i + 4)])
            tail = i
        expected.append((tail, 0))
        assert paths == tables.normal(expected), (k, paths, tables.normal(expected))
