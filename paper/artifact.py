"""Package the proof and executable example independently of the article and film."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
ARCHIVE = PAPER / "smith-proof-artifact.zip"
PREFIX = "Smith_PPA_hard/"
GUIDE = """# Odd-degree SMITH

The main theorem is `SmithOdd.TwoHubs.all_instances_and_all_tours` in
[TwoHubs.lean](lean/SmithOdd/TwoHubs.lean). It gives one pair of polynomial-time
maps that works for every input and every alternative tour.

From the directory containing this file, run the following commands.

* `sh lean/check.sh` builds the pinned project, checks the one-edge example,
  prints the statements and axioms, and replays the modules in the kernel.
  Install elan first. The first build needs the toolchain and dependencies
  specified in [lean-toolchain](lean/lean-toolchain) and [the manifest](lean/lake-manifest.json).
* `python3 -B python/check.py` tests the finite diagrams and the small example
  with Python 3.10 or later. The [Python guide](python/README.md) describes
  the optional large graph run.

[Audit](checks/lean.txt), [kernel replay](checks/kernel.txt),
[finite checks](checks/quick.txt), and [full example](checks/full.txt)
are recorded runs. The two input circuits are in [one-edge.json](python/one-edge.json).
"""


def members():
    yield "README.md", GUIDE.encode()
    for pattern in ("lean/*.lean", "lean/SmithOdd/*.lean", "python/*.py"):
        for path in sorted(ROOT.glob(pattern)):
            yield path.relative_to(ROOT).as_posix(), path.read_bytes()
    for name in (
        "lean/check.sh",
        "lean/check_cube_source.py",
        "lean/lakefile.toml",
        "lean/lake-manifest.json",
        "lean/lean-toolchain",
        "python/one-edge.json",
        "python/README.md",
        "checks/example.json",
        "checks/full.txt",
        "checks/kernel.txt",
        "checks/lean.txt",
        "checks/quick.txt",
    ):
        yield name, (ROOT / name).read_bytes()


def package():
    # Fixed metadata and uncompressed entries keep the digest independent of
    # timestamps, checkout permissions, and the local version of zlib.
    with ZipFile(ARCHIVE, "w") as archive:
        for name, data in members():
            info = ZipInfo(PREFIX + name)
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            archive.writestr(info, data)
    return sha256(ARCHIVE.read_bytes()).hexdigest()


if __name__ == "__main__":
    digest = package()
    print(f"{digest}  {ARCHIVE.name}")
    if digest not in (PAPER / "smith.tex").read_text():
        raise SystemExit("Update the proof archive digest in Appendix C and rebuild.")
