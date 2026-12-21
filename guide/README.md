# Odd-degree SMITH is PPA-complete in Lean 4

[Read the guide](smith-statement.pdf) · [Markdown](Guide.md) · [Formalization](../lean/README.md) · [Current article](../paper/smith.pdf)

The first ten pages give the main statement and a reading route through both directions of the reduction. The list theorem is D001. The square-certificate versions are D002–D004. D005 gives the quantitative reduction and D006 restates it using raw lists. The fourth section explains the matching test. Sections 6 and 8 work through the two directions on different small inputs.

- The [one-edge example](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/) uses the companion Python implementation. Its arithmetic uses the tape size and read count for that implementation.
- [FourVertices.lean](FourVertices.lean) checks the membership example on the complete graph with four vertices. It constructs the promised input, computes both neighbors, rules out a duplicate name for the origin and proves that the opposite leaf decodes to a second tour.
- [Completeness.lean](../lean/Completeness.lean) combines the directions. [MainTheorem.lean](../lean/MainTheorem.lean) gives the graph and time bounds. [Membership.lean](../lean/Membership.lean) supplies the reverse reduction and totality.

## What the catalog covers

[Dependencies.lean](Dependencies.lean) starts at 33 results, including the path results from the previous guide. It walks their Lean types and the types and bodies of definitions in breadth-first order, inspects constructor types and skips theorem proofs. It stops at library code. Directly encountered CSLib Frontier entries are recorded once in the appendix, without further recursion.

The [machine inventory](dependencies.jsonl) has 874 project records and 35 CSLib Frontier records. Grouping generated helpers and constructors with the source declarations gives 747 project entries at depths 0–8 and 34 appendix entries. Each has its source location, mathematical meaning and a note on reading the Lean. The guide shows the original declaration ranges, omitting proofs of theorems. Names and arguments bound by the surrounding section may be implicit in these excerpts. Teal names in the PDF link to catalog entries matched among the dependencies. The numbered links also cover implicit arguments. The index is sorted by the abbreviated names in the headings.

The [Lean run](inventory.log) records all 33 axiom checks. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [standalone project's audit](../lean/checks/README.md) also covers compilation and kernel replay. The explanatory prose is a human-readable interpretation of the source.

## Rebuild

First build the [standalone project](../lean/README.md) using its pinned Lake manifest. The default location relative to this directory is `../lean`. To use a different location set `SMITH_PROJECT` to its absolute path. Use Python 3.10 or newer with ReportLab and pypdf, the Lato and DejaVu font families at the Linux system font paths, and Bash. From this directory run

```sh
bash run.sh
python3 -B generate.py
python3 -B verify.py
```

The first command runs Lean on both the example and the dependency walk. The second checks the notes, regenerates both reading copies and verifies PDF link destinations by page and vertical position. The third checks shortest dependency distances, matching source excerpts, the axiom log and Markdown links. The reading notes are keyed to qualified names in [notes.txt](notes.txt). If the Lean source changes, check the new inventory and source ranges before reusing them. The counts and the reading route are specific to this revision.

For the source excerpts see the [project notice](../lean/NOTICE) and [license](../lean/LICENSE), including the attribution of RawStatement.lean. The appendix uses CSLib Frontier revision `7c25159ebb6c524deab1ccb0128ec99b9b4c1baf` with its [license](CSLib-Frontier-LICENSE.txt) and [notice](CSLib-Frontier-NOTICE.txt).
