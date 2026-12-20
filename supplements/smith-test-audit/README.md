# Do the Lean and Python implementations agree?

**The release has unit tests in Lean and Python. It has no end-to-end comparison of the reduction.** The supplementary tests in this directory run both languages on the same small inputs. All comparisons passed. Their scope is limited to the functions and cases below.

The original audit covered `Smith_PPA_hard` at commit `02936726604a4c24525a723d0c7a179fa1299449`. Paths such as `lean/Example.lean` below are relative to that repository.

## Run the comparison

Use Python 3.10 or newer with assertions enabled. The repository needs its pinned Lean toolchain and a current build. If the Lean sources changed, rebuild them from the repository's `lean` directory with `LEAN_NUM_THREADS=1 lake build SmithOdd`. The comparison itself imports the existing build and creates no graph files.

From the repository root, run

```sh
python3 -B supplements/smith-test-audit/compare.py
```

To use a separate checkout, keep [compare.py](compare.py) and [Oracle.lean](Oracle.lean) together and run the following from their directory.

```sh
python3 -B compare.py --release /path/to/Smith_PPA_hard
```

The Python driver generates the test inputs, runs Lean once with a single thread and compares the returned JSON with fresh Python results. A discrepancy exits with an error. [Recorded output](results.txt) is for Python 3.14.4 and Lean 4.37.0-rc2. The driver never reads this output as an expectation.

## Tests added here

| Comparison | Cases checked |
| --- | --- |
| LEAF evaluation and normalization | Eight pairs of circuits of widths 0 through 3, including duplicate proposals, a one-way proposal, two neighbors at zero, and missing, out-of-range or extra gate arguments. On all 25 vertex inputs combined, compare both proposals, odd degree and the value returned by recovery. |
| Lookup circuits | Compare every output bit of Lean's `Book.leftOut` and `Book.rightOut` with `records.Lookup.evaluate`. All 3,452 evaluations agreed, covering 3,324 distinct combinations of circuit pair, side and record. They include every one of the 2,048 left records in the one-edge example, its nine published records, single-bit perturbations and seeded samples. |
| Selector wires | For every direction list of length 0 through 5, Lean checks its two emission methods agree exactly. Python reconstructs the connections from both released tables. The multisets of undirected wire pairs agree in all 63 cases, totaling 6,075 pairs including chords. |
| Packed selector | The released builder uses only the reverse cell orientation. Compare the actual `construction.selector` output on those six direction lists. The 435 pairs are a subset of the preceding 6,075. The test renumbers local pins and vertices and adds the separately stored chord. It preserves multiplicities and ignores pair order. |
| SMITH on K₄ | On the 24 ordered presentations of tours, compare Lean's `tourEdges`, `certificate`, decoding and `verify` with a small independent Python calculation. Eight presentations represent the supplied cycle up to rotation or reversal. The other 16 are accepted. This Python reference is part of the test, separate from the packed graph checker. |

For normalization the Lean side checks the actual normalized input against the original or the fixed edge. Python checks the corresponding program and the optional original zero answer. This compares their behavior across different representations. Recovery is tested on every name, including names outside the promised solution set. The eight input graphs do not exhaust the possible circuits.

## What was already tested?

* **Lean unit tests.** `lean/Example.lean`, lines 10–47, contains five executable `#guard` checks. They cover the one-edge input, eight incidences in both directions, flags at five left records, and width-zero normalization and recovery. `lean/check.sh` runs this file separately from the proof build, type and axiom checks, and kernel replay.
* **Proofs.** For example, `lean/SmithOdd/HubVerifier.lean`, lines 22–31, proves that the Boolean verifier agrees with the target relation on every instance and word. The separate [statement checks](../smith-statement/Checks.lean) prove general equivalences for graph and LEAF predicates and include concrete examples for rotations, reversals, encodings, K₄, even-degree hubs and width zero. They run separately from the main proof build.
* **Python.** `python/check.py`, lines 22–147, tests circuits, normalization, matching tables, event boundaries, the one-edge fixture and K₄. `python/full_check.py`, lines 10–39, verifies two marked tours and four doubled tours against the large Python graph. The full check was outside this lightweight rerun.
* **Shared fixtures.** `checks/agreement.py`, lines 22–56 and 88–109, inspects Lean source, saved reports and the example. For example, it looks for each recorded name and record in the text of `Example.lean`. It does not invoke Lean.
* **Earlier differential test.** Outside the release, `lean/ReadCrosscheck.lean` and `test_selector_reads.py` compare the local selector with the earlier `selector_chord.construct`. That comparison also passed using current Lean modules. On Linux, add `--legacy-test test_selector_reads.py` to the workspace command to run this optional older Python implementation on the same Lean wire lists.

To rerun the small existing checks from the reviewed repository root, use

```sh
python3 -B python/check.py
python3 -B checks/agreement.py
(cd lean && LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false Example.lean)
```

## What would full agreement mean?

`lean/SmithOdd/TwoHubs.lean`, lines 83–89 and 116–126, proves the existence of polynomial-time build and decode maps. The proof uses uniform gate networks whose existence is established in `LeafBook.lean`, lines 80–87. Python chooses concrete optimized gate lists in `python/records.py`, lines 126–220. Equal truth tables can yield different numbers of gates, different numbers of graph vertices and different graph labels. The theorem supplies no unique executable graph to compare byte for byte.

To test the whole construction, first specify a common concrete gate list and ordering, graph labeling, tour convention and rule for selecting the answer from the two halves. Compare successive outputs on small inputs before attempting the large graph. If the desired claim is correctness for all input sizes, a proof that the implementation realizes the Lean specification would be needed beyond these finite tests.
