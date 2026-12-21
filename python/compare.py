"""Evaluate Lean definitions and compare their actual outputs with Python."""

import ast
import os
import re
import subprocess
from itertools import product
from pathlib import Path
from types import SimpleNamespace

import tables as ref
from compact_graph import contacts, folded
from joint import TIPS, N, cells
from ring_checks import pairs, signal, target
from selector import template


def read():
    here = Path(__file__).parent.resolve()
    project = Path(os.getenv("SMITH_PROJECT", here.parent / "lean")).resolve()
    dump = subprocess.check_output(
        [
            "lake",
            "env",
            "lean",
            "-j1",
            "-DautoImplicit=false",
            str(here / "Compare.lean"),
        ],
        cwd=project,
        text=True,
        env={**os.environ, "LEAN_NUM_THREADS": "1"},
    )
    for line in re.split(r"\n(?=[a-z])", dump.strip()):
        key, val = line.split(" ", 1)
        yield key, ast.literal_eval(val)


def check():
    table = iter(read())

    def item(key):
        name, value = next(table)
        assert key == name, (key, name)
        return value

    sel = template()
    assert item("before") == sel.begin
    assert item("after") == sel.post
    labels = contacts(SimpleNamespace(negative=set()), [19], 0)
    labels[1] = sel.center[1]
    labels[8:14] = range(26, 32)  # Names in the extended window for the ring.
    assert item("ports") == labels
    third = ref.rows(sel.size, sel.begin, sel.center, sel.post)[-1]
    opened = [e for e in third if 0 not in e]
    for a, t, x in product(range(2), repeat=3):
        if not t and not x:
            assert item("folded") == folded(a)
            shared = [
                (i, 14 + j) for j, i in enumerate([7, 8, 9, 10, 11, 13])
            ] + signal(14, a)
            assert pairs(item("shared")) == pairs(shared)
        ctrl = signal(1, t) + signal(7, x) + signal(13, a)
        d = [(0, 25)] + ctrl
        assert pairs(item("local")) == pairs(opened + d)
        assert pairs(item("outside")) == pairs(
            opened + [(0, 31)] + ctrl + signal(25, a)
        )
        for y in range(2):
            assert pairs(item("data")) == pairs(d + signal(19, y))
    print(
        "Lean and Python agree on both routes, all ports, both folds and splits, 8 local and extended exteriors and 16 data matchings."
    )
    for k in [0, 1, 2, 3, 10, 21]:

        def vert(i):
            return 1000 + i if i >= 0 else -i

        assert item("size") == N + 8 * k
        wires = cells(k) + [(-12, -13), TIPS]
        assert pairs(item("wires")) == pairs((vert(i), vert(j)) for i, j in wires)
        for y in range(2):
            assert pairs(item("target")) == target(y, k)
        print(
            "Matched chord, full wiring and both passive targets for",
            k,
            "additional reads.",
        )
    assert next(table, None) is None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    check()
