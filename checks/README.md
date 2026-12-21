# Verification

## From a source checkout

Run `bash checks/check.sh` at the repository root with Bash and Python 3.10 or later. No movies, third-party Python packages or compiled Lean objects are required for these tests.

* [Python log](python.log) covers 378 proposal instances, 3,008 incidences in both directions, 14,184 open centers, 348 assembled active holes in the y ring, and round trips of eight marked and 24 doubled tours in three examples. The CLI tests exercise both input formats, the zero-width fallback, both graph exports and candidate rejection. The final obstruction check is a separate restricted result described [here](../python/obstruction.md).
* [verify.py](verify.py) checks the graph data independently of the compiler. It tests all 122,216 edges, degrees, connectivity of each of the four tours, two vertex lists, the public gap and all 1,016 phase readings.
* [agreement.py](agreement.py) compares the selector commands and ring tables with the article, recompiles both descriptions of the example, checks the phases and decodings, checks the recorded module inventory, and compares scripts, transcripts, sentence players and subtitles. With `--media PATH_TO_SITE`, it also checks the published film hashes, audio and video durations, chapters and encoding with ffprobe.

To check the worked example against a fresh export, run `python3 -B explorer/build.py` and `git diff --exit-code -- explorer`. The graph files should remain unchanged.

## With Lean installed

Run these commands from the repository root.

```sh
(cd lean && bash check.sh)
(cd lean && bash checks/replay.sh --all)
python3 -B python/compare.py
python3 -B python/compare_records.py
```

[Lean verification](../lean/checks/README.md) covers the pinned statement, imports, allowed axioms and kernel replay. [The guide checks](../guide/README.md) include the membership example on four vertices. The [cross-language log](lean-python.log) records two further comparisons.

1. [Compare.lean](../python/Compare.lean) evaluates the routes, ports, controls, folds, splits, eight local and extended exteriors, sixteen data matchings and the ring tables with 0, 1, 2, 3, 10 and 21 additional reads. [compare.py](../python/compare.py) evaluates the Python functions on the same arguments.
2. [Oracle.lean](../python/Oracle.lean) and [compare_records.py](../python/compare_records.py) check all 24 presentations of tours of the complete graph on four vertices. The verifier accepts 16 and rejects the eight rotations or reversals of the supplied tour. They also compare normalization, neighbors, parity and recovery on eight circuit inputs with 25 names. The lookup tests exhaust all records for widths zero and one. For the larger fixtures they include all candidate canonical records and sampled bit strings.

### What agrees on a rejected record?

The compact Python gates use the validity check to save gates. For example, an isolated vertex is invalid. Once rejected, its leaf flag has no effect on an accepted assignment. In the invalid width-zero left record `0`, Lean returns `0000` and the compact circuit returns `0101`. The leading validity bit is zero in both.

Across 2,954 tested lookups the compact circuit agrees with Lean on every validity bit and every output of all 26 accepted records. Unused outputs differ on 131 rejected records. The separate `total_fields=True` comparison in [darts.py](../python/darts.py) evaluates the rank and leaf flags with Lean’s defaults even on invalid data. It matches all output bits of all 2,954 rows. The worked graph uses the compact gates. These are finite tests. Lean proves correctness of its own construction independently of the Python implementation.

## Article, guide and site

The [paper build](../paper/README.md) checks the [citation ledger](citations/README.md) and single-file package. The [guide build](../guide/README.md) checks the dependency inventory, declaration ranges and PDF destinations. The [site tests](../pages/README.md) cover video playback, links and interactive controls.
