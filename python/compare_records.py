#!/usr/bin/env python3
"""Run the release's Python and Lean on the same small inputs. See README.md."""

import itertools
import json
import os
import random
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = Path(os.getenv("SMITH_PROJECT", HERE.parent / "lean")).resolve()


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


def possible_records(n, left):
    """Include every possible canonical vertex, edge or dart, even for sparse inputs."""
    names = [word(x) for x in itertools.product((0, 1), repeat=n)]
    pad = "0" * (2 * n)
    if left:
        for x in names:
            yield "0" + x + x + pad
        for x, y in itertools.combinations(names, 2):
            yield "1" + pad + x + y
    else:
        for x, y in itertools.permutations(names, 2):
            for flag in ("001", "100", "010"):
                yield flag + "".join(
                    x + y if b == "1" else pad for b in flag[2] + flag[:2]
                )


def prepare(root):
    from darts import Tape

    rng = random.Random(52904)
    batches = []
    specs = []
    for n, a, b in cases(root):
        spec = {"width": n, "format": "circuit-code", "neighbors": [a, b]}
        specs.append(spec)
        p = Tape(spec)
        batch = {
            "width": n,
            "neighbors": [[c.get("gates", []), c.get("outputs", [])] for c in (a, b)],
        }
        for key, side in [("leftRows", p.left), ("rightRows", p.right)]:
            width = side.width
            assert width == (1 + 2 * (2 * n) if key == "leftRows" else 3 + 3 * (2 * n))
            inputs = {"0" * width, "1" * width}
            for _ in range(80):
                inputs.add(word(rng.randrange(2) for _ in range(width)))
            if n <= 1:
                inputs.update(
                    word(bits) for bits in itertools.product((0, 1), repeat=width)
                )
            inputs.update(possible_records(n, key == "leftRows"))
            batch[key] = sorted(inputs)
        batches.append(batch)
    return specs, batches


def run_lean(batches):
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DautoImplicit=false",
            "--run",
            str(HERE / "Oracle.lean"),
        ],
        cwd=PROJECT,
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
    from darts import Tape, lookup, normalize
    from records import FIXED_EDGE, Gates, circuit

    vertices = rows = accepted = differences = 0
    for index, (spec, batch, result) in enumerate(
        zip(specs, batches, actual, strict=True)
    ):
        n = spec["width"]
        p = Tape(spec)
        normalized, solved = normalize(spec)
        kept = solved is None
        assert result["known"] == kept, ("known", index)
        assert result["kept"] if kept else result["fixed"], ("normalize", index)
        assert vars(normalized) == vars(p if kept else Tape(FIXED_EDGE)), index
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
            full = lookup(n, proposals, key == "left", total_fields=True)
            for s, lean in zip(inputs, result[key], strict=True):
                _, output = side.evaluate(tuple(map(int, s)))
                python = word(output)
                total = word(full.evaluate(tuple(map(int, s)))[1])
                assert lean == total, ("total lookup", index, key, s, lean, total)
                assert lean[0] == python[0], ("validity", index, key, s)
                if lean[0] == "1":
                    accepted += 1
                    assert lean == python, (
                        "accepted lookup",
                        index,
                        key,
                        s,
                        lean,
                        python,
                    )
                elif lean != python:
                    differences += 1
                rows += 1
    print(
        f"Matched normalization on {len(specs)} inputs and neighbor, odd and recovery values on {vertices} names."
    )
    print(f"Matched {rows} total lookup outputs including rejected records.")
    print(
        f"Compact circuit matched all {rows} validity bits and all {accepted} accepted records."
    )
    print(f"Unused outputs differed on {differences} rejected records.")


def edge(x, y):
    return (min(x, y), max(x, y))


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
    print(
        "Matched all 24 K4 presentations, including 16 accepted alternatives and 8 rotations or reversals."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    specs, batches = prepare(HERE.parent)
    results = run_lean(batches)
    check_k4(results["k4"])
    check_lookups(specs, batches, results["rows"])
