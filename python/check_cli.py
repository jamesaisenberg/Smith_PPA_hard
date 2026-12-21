"""Exercise the documented command on independent files, including bad answers."""

import gzip
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
example = here / "one-edge.json"
explorer = here.parent / "explorer"


def run(*args, error=None):
    result = subprocess.run(
        [sys.executable, "-B", str(here / "construction.py"), *args],
        text=True,
        capture_output=True,
    )
    if error is not None:
        assert result.returncode == 2 and error in result.stderr, result
    else:
        assert result.returncode == 0, result.stderr
    return result.stdout


def check():
    with TemporaryDirectory() as temp:
        root = Path(temp)
        for variant in ("ordinary", "marked"):
            folder = root / variant
            command = [example, "--variant", variant]
            run(*command, "--example-leaf", "1", "--write-dir", folder)
            with gzip.open(folder / "graph.txt.gz", "rt") as f:
                n, m = map(int, f.readline().split())
                assert sum(1 for _ in f) == m
            assert (n, m) == (
                (69984, 122216) if variant == "ordinary" else (34992, 61108)
            )
            run(
                *command, "--candidate", folder / "given.txt.gz", error="supplied cycle"
            )
            alt = folder / "alternative.txt.gz"
            assert "source answer '1'" in run(*command, "--candidate", alt)
            with gzip.open(alt, "rt") as f:
                assert int(f.readline()) == n
                rows = f.readlines()
            changed = root / "changed.txt"
            changed.write_text("".join(reversed(rows[17:] + rows[:17])))
            assert "source answer '1'" in run(*command, "--candidate", changed)
            changed.write_text("".join(rows[:-1] + rows[:1]))
            run(*command, "--candidate", changed, error="repeats")
        ordinary = [example, "--variant", "ordinary", "--candidate"]
        assert "source answer '1'" in run(*ordinary, explorer / "tour-01.txt")
        run(*ordinary, explorer / "tour-00.txt", error="supplied cycle")
        signed = root / "signed.json"
        signed.write_text(
            json.dumps(
                {"width": 1, "neighbors": [{"outputs": [True]}, {"outputs": [False]}]}
            )
        )
        assert json.loads(run(signed, "--summary-only")) == json.loads(
            run(example, "--summary-only")
        )
        signed.write_text('{"width":0,"neighbors":[{"outputs":[]},{"outputs":[]}]}')
        assert "source answer ''" in run(
            signed, "--variant", "ordinary", "--example-leaf", "1"
        )
        signed.write_text('{"width":1,"neighbors":[{"outputs":[0]},{"outputs":[1]}]}')
        run(signed, error="literal")
        signed.write_text(
            '{"width":1,"format":"circuit-code","neighbors":[{"outputs":[-1]},{}]}'
        )
        run(signed, error="natural wire")
    print(
        "CLI passed both graph exports, candidate recovery, rotations, reversals, invalid inputs and width zero."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check()
