# Odd-degree SMITH is PPA-complete

Given an explicit finite simple graph with odd degrees and a Hamiltonian cycle, find a cycle with a different **undirected edge set**. A cyclic shift or reversal does not count.

The reduction from circuit LEAF outputs two adjacent vertices of equal odd degree. Every other vertex is cubic. The solver gets the graph and the supplied tour, with no marked edge and no specified hubs. **Every valid alternative tour decodes to a LEAF answer.** The hub degrees can grow. This leaves cubic SMITH open.

[Project website](https://jamesaisenberg.github.io/Smith_PPA_hard/) · [Read the paper](https://jamesaisenberg.github.io/Smith_PPA_hard/smith.pdf) · [Browse the Lean statement](lean/SmithOdd/TwoHubs.lean) · [Read the narrated walkthrough](film/Transcript.md)

[Proof film](https://jamesaisenberg.github.io/Smith_PPA_hard/#film) · [Worked example](https://jamesaisenberg.github.io/Smith_PPA_hard/#worked-example) · [Full graph film](https://jamesaisenberg.github.io/Smith_PPA_hard/#full-graph) · [Graph map](https://jamesaisenberg.github.io/Smith_PPA_hard/graph.html)

## Start with one edge

Open the [interactive construction explorer](https://jamesaisenberg.github.io/Smith_PPA_hard/) and start at positions 4 and 5. Then try a leaf in **Selector**. Under **Four ends**, compare the exteriors in the ten-position ring. In **Storage**, display the wires and move through all 30 holes. **Decode** lets you inspect both halves of all four tours. **Rotation** explains membership on four vertices.

Two short companion films follow [a worked example](https://jamesaisenberg.github.io/Smith_PPA_hard/#worked-example) and [the entire output graph](https://jamesaisenberg.github.io/Smith_PPA_hard/#full-graph). The [full graph guide](film/atlas/README.md) explains how to generate the edge list, tours, zoomable maps and size estimates.

The one-bit circuits always propose 1 and 0, so the only edge joins 0 to 1. Seven internal vertices make eight incidences. On the completed tapes there is one public change per leaf. A marked tour chooses a gap realizing this change. The final two-edge cut gives ordered pairs of marked tours. We supply `00`. All three possible answers `01`, `10` and `11` reveal leaf 1.

| Article | What to compare | Lean entry points in [SmithOdd](lean/SmithOdd) | Explorer | Main film chapters |
|---|---|---|---|---|
| 1 | Edge sets, odd degrees, zero as an answer | [Problem](lean/SmithOdd/Problem.lean), [LeafSource](lean/SmithOdd/LeafSource.lean) | Rotation | 1–3 |
| 2–3 | [Records and predicates](python/records.py) | [LeafTables](lean/SmithOdd/LeafTables.lean), [LeafSteps](lean/SmithOdd/LeafSteps.lean), [Example](lean/Example.lean) | Incidence, Selector | 9–16 |
| 3.1 | [Colored-cube lemma](lean/ColoredCube.md) | [CubeCorrespondence](lean/SmithOdd/CubeCorrespondence.lean) | Selector gives the marks | See article |
| 4–6 | [Wiring and visits](python/construction.py) | [HubGraph](lean/SmithOdd/HubGraph.lean), [RingExit](lean/SmithOdd/RingExit.lean), [MixedPlan](lean/SmithOdd/MixedPlan.lean) | Four ends | 6, 17–21 |
| 7–8 | [Read and chord checks](python/tables.py) | [LeafRegular](lean/SmithOdd/LeafRegular.lean), [SelectorJoint](lean/SmithOdd/SelectorJoint.lean), [ReadChain](lean/SmithOdd/ReadChain.lean) | Four ends, Storage | 22–26 |
| 9 | [Tour verification](python/full_check.py) and doubling | [DoubleTour](lean/SmithOdd/DoubleTour.lean), [PPAHardness](lean/SmithOdd/PPAHardness.lean), [TwoHubs](lean/SmithOdd/TwoHubs.lean) | Decode | 4–5, 27–29 |
| 10 | Thomason's rotation argument for membership | Mathematical proof in the article | Rotation | 2 |

## What has been verified

* **Lean 4** proves uniform polynomial-time hardness, including normalization for all circuit inputs, the output promise, existence of an alternative in each output graph and decoding for every alternative. It also proves the [colored-cube correspondence](lean/ColoredCube.md) with Hajiaghayi's statement. The graph proof has no dependency on that lemma.
* **The article** gives a self-contained construction, the marked-tour bijection and the classical membership proof. Membership on arbitrary odd-degree instances and exact tour counts are outside the main Lean statement.
* **Python** chooses specific lookup circuits. Their measured sizes, the implementation and the illustrations are checked examples. There is no verified code extraction claim. The full example has **68,046,004 vertices and 119,080,180 edges**. Test the local pieces first.

## Reproduce the results

From the repository root, with Python 3.10+ and assertions enabled, run the light checks.

```sh
python3 -B python/check.py
python3 -B paper/check.py
python3 -B checks/agreement.py
```

| Task | Command or guide |
|---|---|
| Lean build, example, axiom audit and kernel replay | [Lean guide](lean/README.md) and `sh lean/check.sh` |
| PDF and single-file pdfLaTeX ZIP | [Paper guide](paper/README.md) and `sh paper/build.sh` |
| Rebuild the shared data and offline page | `python3 -B python/example.py` then `python3 -B explorer/build.py` |
| Verify the large streamed graph and all six tours | [Python guide](python/README.md) and `python3 -B python/full_check.py` |
| Read the Lean theorem and recursively inspect its definitions | [Statement guide](supplements/smith-statement/smith-statement.pdf) and [companion checks](supplements/smith-statement/README.md) |
| Compare Lean and Python on shared test inputs | [Comparison scope](supplements/smith-test-audit/README.md) and `python3 -B supplements/smith-test-audit/compare.py` |
| Reproduce the public site | [Pages build and browser tests](pages/README.md) |
| Three narrated films, diagrams and captions | [Rendering instructions](film/README.md) |

The [verification notes](checks/README.md) explain the checks, reviews and limitations. The [shared data](checks/example.json) record the concrete circuits' output sizes, records, ring examples, tapes and component counts. Generated graph streams, dependency caches and speech models stay local. The rendered movies are on the Pages branch.

## License

The following licenses cover original work in this repository and on the [project website](https://jamesaisenberg.github.io/Smith_PPA_hard/).

* **Code** is licensed under the [Apache License 2.0](LICENSE). This includes the original Lean formalization, Python and C++ implementations, tests, build scripts, website and visualization code, and film rendering tools.
* **Paper, documentation and media** are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY-4.0). This includes the LaTeX manuscript, PDF, figures, explanatory text, videos, narration, transcripts and captions. For CC BY attribution, credit James Aisenberg, *Odd-degree SMITH is PPA-complete*, link to the [project](https://github.com/jamesaisenberg/Smith_PPA_hard) and the [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.

**Exception for Hajiaghayi’s Lean sources.** Both [ChevalleyDefs.lean](lean/SmithOdd/ChevalleyDefs.lean) and [ChevalleyStatement.lean](lean/SmithOdd/ChevalleyStatement.lean) are excluded in full from both project licenses. This exclusion follows the adapted definitions and theorem statements wherever reproduced. Our independent [proof of the colored-cube correspondence](lean/SmithOdd/CubeCorrespondence.lean) is covered by Apache 2.0.

Third-party materials retain their own terms. See [NOTICE](NOTICE), the [source comparison](lean/ColoredCube.md#source-correspondence) and the [CSLib Frontier notices](supplements/smith-statement/CSLib-Frontier-NOTICE.txt).
