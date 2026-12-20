#!/usr/bin/env python3
"""Run the release's Python and Lean on the same small inputs. See README.md."""

import argparse
import itertools
import json
import os
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_RELEASE = HERE.parents[1]


def word(bits):
    return "".join(str(int(b)) for b in bits)


def code(gates, outputs):
    return {"gates": gates, "outputs": outputs}


def cases(root):
    # Keep the first two entries fixed. The second uses the published fixture.
    example = json.loads((root / "python/one-edge.json").read_text())
    assert example["format"] == "circuit-code" and example["width"] == 1
    neg = code([["not", [0]]], [1])
    one = code([["true", []]], [1])
    tricky = code(
        [
            ["and", [0]],
            ["not", []],
            ["or", [10**100, 3, 0]],
            ["false", [0]],
            ["and", [4, 1]],
        ],
        [6, 2, 1],
    )
    return [
        (0, {}, {}),
        (1, *example["neighbors"]),
        (1, {}, {}),
        (1, neg, neg),
        (1, one, one),
        (2, code([["not", [0]]], [2, 1]), code([["not", [1]]], [0, 2])),
        (2, tricky, {}),
        (
            3,
            code([["or", [0, 1]], ["not", [0]]], [1, 2, 3]),
            code([["and", [2, 0]]], [1, 2, 3]),
        ),
    ]


def prepare(root):
    from records import Program

    fixture = json.loads((root / "checks/example.json").read_text())
    rng = random.Random(52904)
    batches = []
    specs = []
    for index, (n, a, b) in enumerate(cases(root)):
        spec = {"width": n, "format": "circuit-code", "neighbors": [a, b]}
        specs.append(spec)
        p = Program(spec)
        batch = {
            "width": n,
            "neighbors": [[c.get("gates", []), c.get("outputs", [])] for c in (a, b)],
        }
        for key, side in [("leftRows", p.left), ("rightRows", p.right)]:
            width = side.width
            assert width == (1 + 2 * (2 * n + 3) if key == "leftRows" else 3 + 3 * (2 * n + 3))
            inputs = {"0" * width, "1" * width}
            for _ in range(80):
                inputs.add(word(rng.randrange(2) for _ in range(width)))
            if index == 1:
                for row in fixture["nodes"]:
                    s = row["record"]
                    if len(s) == width:
                        inputs.add(s)
                        for j in range(width):
                            t = "1" if s[j] == "0" else "0"
                            inputs.add(s[:j] + t + s[j + 1 :])
            batch[key] = sorted(inputs)
            if index == 1 and key == "leftRows":
                # Repeat sampled rows deliberately in the full 11-bit truth table.
                batch[key].extend(word(bits) for bits in itertools.product((0, 1), repeat=width))
        batches.append(batch)
    return specs, batches


def run_lean(root, batches):
    proc = subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "--run", str(HERE / "Oracle.lean")],
        cwd=root / "lean",
        env={**os.environ, "LEAN_NUM_THREADS": "1"},
        input=json.dumps(batches),
        capture_output=True,
        text=True,
        timeout=180,
    )
    if proc.returncode:
        raise SystemExit(proc.stderr + proc.stdout[:3000])
    return json.loads(proc.stdout)


def check_lookups(specs, batches, actual):
    from circuit_code import translate
    from records import FIXED_EDGE, Gates, Program, circuit, normalize

    vertices = rows = unique = 0
    for index, (spec, batch, result) in enumerate(zip(specs, batches, actual, strict=True)):
        n = spec["width"]
        p = Program(spec)
        normalized, solved = normalize(spec)
        kept = solved is None
        assert result["known"] == kept, ("known", index)
        assert result["kept"] if kept else result["fixed"], ("normalize", index)
        assert normalized.events == (p if kept else Program(FIXED_EDGE)).events, index
        if not kept:
            assert solved == "0" * n, index
        names = {word(x) for x in itertools.product((0, 1), repeat=n)}
        proposals = [circuit(translate(c, n), n) for c in spec["neighbors"]]
        for v in result["vertices"]:
            s = v["name"]
            names.remove(s)
            raw = tuple(b == "1" for b in s)
            expected = [word(f(Gates(n), raw)) for f in proposals]
            assert v["neighbors"] == expected, ("neighbor", index, s)
            try:
                p.endpoint(s)
                odd = True
            except ValueError:
                odd = False
            assert v["odd"] == odd, ("oddAt", index, s)
            assert v["recover"] == (s if kept else solved), ("recover", index, s)
            vertices += 1
        assert not names, index
        for key, side in [("left", p.left), ("right", p.right)]:
            inputs = batch[key + "Rows"]
            unique += len(set(inputs))
            for s, lean in zip(inputs, result[key], strict=True):
                _, output = side.evaluate(tuple(map(int, s)))
                python = word(output)
                assert lean == python, ("lookup", index, key, s, lean, python)
                rows += 1
    print(f"Matched normalization on {len(specs)} inputs and neighbor, odd and recovery values on {vertices} names.")
    print(f"Matched {rows} complete lookup outputs ({unique} distinct records within their cases and sides).")


def edge(x, y):
    return (min(x, y), max(x, y))


def compare_packed(k, r, n, legs):
    from construction import CHORD, selector

    # The real selector visits ordinary slots last to first and uses reverse cells.
    # Its internal vertices start at 0. Pin i is stored at the array index -i.
    slots = list(range(1, 6 * k, 6)) + [6 * k + 21]
    labels, order, local = selector(slots, 6 * k, None)
    assert len(labels) == r and list(order) == list(range(n))
    assert len(local) == n + r - 1
    assert list(labels[14:]) == [a + j for a in reversed(slots[:-1]) for j in range(6)]

    def label(i):
        return -i if i < 0 else i + r

    expected = Counter([edge(*map(label, CHORD))])
    for i in range(1 - r, n):
        j = local[i]
        # The entry is wired by the parent. The chord is added separately.
        if i == 0 or i in CHORD:
            assert j == -(2**31)
            continue
        assert i != j and 1 - r <= j < n and local[j] == i
        if i < j:
            expected[edge(label(i), label(j))] += 1
    assert legs == expected, ("packed selector", k, legs - expected, expected - legs)


def table_wires(k, mask, r):
    """Use both release cell tables. This extension exercises the unused orientation too."""
    from construction import CHORD
    from tables import chord_wires, read_wires

    def join(j):
        return r + 58 + 24 * j + 3 if j < k else 1

    def base(i):
        if i == 1:
            return join(0)
        return i if i < 14 else r + i - 14

    result = Counter([edge(CHORD[0] + r, CHORD[1] + r)])
    result.update(edge(base(a), base(b)) for a, b in chord_wires)
    for j in range(k):
        def cell(i):
            if i < 24:
                return r + 58 + 24 * j + i
            if i < 30:
                return 14 + 6 * j + i - 24
            assert i == 30
            return join(j + 1)

        result.update(edge(cell(a), cell(b)) for a, b in read_wires[(mask >> j) & 1])
    return result


def check_selectors(selectors, old_test):
    remaining = {(k, mask) for k in range(6) for mask in range(1 << k)}
    count = used = 0
    legacy = []
    for row in selectors:
        k, mask, r, n = (row[x] for x in ("k", "mask", "r", "n"))
        remaining.remove((k, mask))
        assert (r, n) == (14 + 6 * k, 58 + 24 * k)
        legs = Counter(edge(*e) for e in row["legs"])
        assert legs == table_wires(k, mask, r), ("selector tables", k, mask)
        count += len(row["legs"])
        if mask == 2**k - 1:
            compare_packed(k, r, n, legs)
            used += len(row["legs"])
        if old_test:
            legacy.append(f"{k} {mask} {r} {n} {row['legs']}")
    assert not remaining
    print(f"Matched {count} wire pairs across {len(selectors)} direction lists using both release tables.")
    print(f"Matched {used} of these pairs with the packed release selector on lengths 0 through 5.")
    if old_test:
        print("Running the earlier workspace selector test separately.", flush=True)
        subprocess.run(
            [sys.executable, "-B", str(old_test.resolve()), "/dev/stdin"],
            text=True, input="\n".join(legacy), check=True, timeout=30,
        )


def check_k4(tests):
    def edges(p):
        return {edge(x, y) for x, y in zip(p, p[1:] + p[:1])}

    given = (1, 2, 3, 4)
    todo = set(itertools.permutations(given))
    accepted = 0
    for test in tests:
        p = tuple(test["tour"])
        todo.remove(p)
        different = edges(p) != edges(given)
        assert test["different"] == test["accepted"] == different, ("K4", p)
        expected = "".join("1" * (v - 1) + "0" * (5 - v) for v in p)
        assert test["word"] == expected and tuple(test["decoded"]) == p, ("K4 code", p)
        accepted += different
    assert not todo and accepted == 16
    print("Matched all 24 K4 presentations, including 16 accepted alternatives and 8 rotations or reversals.")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", type=Path, default=DEFAULT_RELEASE, help="Path to the built repository")
    parser.add_argument("--legacy-test", type=Path, help="Optional original workspace test_selector_reads.py")
    args = parser.parse_args()
    root = args.release.resolve()
    if not (root / "lean/SmithOdd/TwoHubs.lean").is_file():
        raise SystemExit("Specify the built Smith_PPA_hard repository with --release.")
    sys.path.insert(0, str(root / "python"))
    specs, batches = prepare(root)
    data = run_lean(root, batches)
    check_lookups(specs, batches, data["rows"])
    check_selectors(data["selectors"], args.legacy_test)
    check_k4(data["k4"])


if __name__ == "__main__":
    main()
