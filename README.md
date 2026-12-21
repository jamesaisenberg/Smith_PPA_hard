# A polynomial-time reduction from LEAF to odd-degree SMITH

James Aisenberg

[Read the standalone statement](Challenge.lean) · [Read the proof of that statement](Solution.lean) · [Paper](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/fa664bf706d38a58a358e248c2e295a9d13b68fb/paper/smith.pdf) · [Interactive construction and films](https://jamesaisenberg.github.io/Smith_PPA_hard/)

Given a Hamiltonian cycle in a finite simple undirected graph of odd degrees, find a Hamiltonian cycle with a different undirected edge set. Papadimitriou asked whether this problem is PPA-complete in [open problem (4), p. 530](https://doi.org/10.1016/S0022-0000%2805%2980063-7). The theorem checked here proves the hardness direction.

## What the comparison checks

The single target is `SmithReduction.leaf_to_odd_smith`. One pair of polynomial-time functions works for all inputs.

* **Input.** Two circuits each propose a neighbor of an n-bit string. Only reciprocal proposals between distinct strings give an edge. Duplicates count once. A valid answer is a nonzero leaf, or zero if its degree is even. This covers width zero and an invalid starting leaf. The statement defines evaluation even for malformed gates and wire references.
* **Construction.** The builder outputs the vertex list, edge list and a Hamiltonian cycle. Adjacency ignores loops and multiplicity, and degrees count only declared vertices. Every degree is odd. There is an edge whose endpoints have equal degree and every other vertex has degree three. The instance always has another tour.
* **Decoding.** Given the original input and any Hamiltonian cycle with a different undirected edge set, the decoder returns a valid answer. The closing edge counts. Reversal or cyclic rotation cannot qualify. The solver has no obligation to retain a particular edge.
* **Cost.** Both functions run on deterministic binary multitape Turing machines in polynomial time and space in the length of their encoded inputs. The width is unary. Wire and vertex numbers are binary. The cost of encoding the graph and supplied tour is included.

[Challenge.lean](Challenge.lean) imports only CSLib and Mathlib. Its single intentional `sorry` marks the proposition to be checked. [Solution.lean](Solution.lean) independently declares the same definitions and proves the theorem without importing Challenge. It proves agreement with CSLib Frontier's input encoding and LEAF answers, preserves the output bit string when erasing the promise proofs, and identifies the neighbor counts and alternative tours. It then applies [`SmithOdd.TwoHubs.all_instances_and_all_tours`](SmithOdd/TwoHubs.lean).

The abstract hardness theorems in [PPAHardness.lean](SmithOdd/PPAHardness.lean) and [TwoHubs.lean](SmithOdd/TwoHubs.lean) use [Schlesinger's completeness theorem for circuit LEAF](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/Completeness.lean). The comparator target gives the explicit reduction. The membership argument is in Section 10 of the paper. Whether cubic SMITH is PPA-complete remains open. The theorem permits the two distinguished degrees to be three and makes no separate unboundedness assertion.

## Where the construction happens

1. [LeafTables](SmithOdd/LeafTables.lean) and [LeafSteps](SmithOdd/LeafSteps.lean) turn circuit incidences into two records and a sequence of tests. A public change identifies a leaf. Each private change has a partner obtained by flipping its target bit.
2. [HubGraph](SmithOdd/HubGraph.lean), [RingExit](SmithOdd/RingExit.lean) and [MixedPlan](SmithOdd/MixedPlan.lean) turn the tests into connectivity questions. A tour through a marked edge selects a position on a ring.
3. [LeafRegular](SmithOdd/LeafRegular.lean), [SelectorJoint](SmithOdd/SelectorJoint.lean) and [ReadChain](SmithOdd/ReadChain.lean) control the storage rings. Their role is to exclude spurious exits at private changes and between tests.
4. [DoubleGraph](SmithOdd/DoubleGraph.lean) and [DoubleTour](SmithOdd/DoubleTour.lean) join two copies across the deleted marked edges. A second tour must change what happens in at least one copy, so the answer can be recovered without imposing a marked-edge condition.

## Reproduce the checks

Use elan with the committed toolchain and manifest. From the root of a fresh checkout on Linux with Bubblewrap available, run the comparison before building anything else.

```sh
lake comparator
lake build Solution
lake env leanchecker --verbose Solution
```

The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on a push to this branch. A preflight does not register a result.

## Provenance and review

The manuscript and Lean proof were developed together under James Aisenberg's direction. The proof was generated using OpenAI's GPT 6.3 Astra and Anthropic's Fable 5.2 and Opus 5.5. The [metadata](formalization.yaml) describe the roles of automation, review scope and prior work. The original project has [review notes](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/fa664bf706d38a58a358e248c2e295a9d13b68fb/checks/README.md). These are AI-assisted checks. No independent human peer review is claimed.

This branch contains the full 217-module dependency closure of the [original graph theorem](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/fa664bf706d38a58a358e248c2e295a9d13b68fb/lean/SmithOdd), with 26 files migrated to the Lean module system. The statement and the proof relating it to the original definitions are new here. Hajiaghayi's work influenced the treatment of complete records, as discussed in Section 1.1 of the paper. The separate colored-cube application and its adapted Lean sources are outside this snapshot.

This code is available under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) and [CSLib Frontier's upstream notices](CSLib-Frontier-NOTICE.txt). The manuscript and films linked above are distributed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
