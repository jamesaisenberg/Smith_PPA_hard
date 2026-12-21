# Polynomial-time reductions between circuit LEAF and odd-degree SMITH

James Aisenberg

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Class theorems](Completeness.lean) · [Paper](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/c9d825fbf7c97c8ff799f4278ac3d8f8edfd9ba2/paper/smith.pdf) · [Explorer and films](https://jamesaisenberg.github.io/Smith_PPA_hard/)

Given a Hamiltonian cycle in a finite simple undirected graph of odd degrees, find a Hamiltonian cycle with a different undirected edge set. Papadimitriou asked whether this problem is PPA-complete in [open problem (4), p. 530](https://doi.org/10.1016/S0022-0000%2805%2980063-7). This branch gives both directions of the proof, using the four-read construction for hardness. **Whether cubic SMITH is PPA-complete remains open.**

## What the comparison checks

[Challenge.lean](Challenge.lean) imports only CSLib and Mathlib. Each of its two intentional `sorry` placeholders marks a proposition for comparison. [Solution.lean](Solution.lean) defines the same problems independently, proves agreement with the encodings and relations in the development, and proves both propositions.

1. **From LEAF to SMITH.** In `SmithReduction.leaf_to_odd_smith`, one builder and decoder work for every input. Two circuits propose neighbors of each bit string. Distinct strings are adjacent when the proposals are mutual. Duplicate proposals count once. An answer is a nonzero vertex of degree one, or zero if its degree is even. This convention includes width zero and a starting vertex that is already an answer.

   The builder outputs a vertex list, an edge list and a Hamiltonian cycle. Exactly two vertices have degree greater than three. They are adjacent and have equal odd degree. The common degree is unbounded over inputs. All other vertices are cubic. Another tour exists. The decoder takes the original input and **any** second tour, even one that omits the exceptional edge. Undirected edge sets include the closing edge, so a rotation or reversal of the given tour does not qualify.

2. **From SMITH to LEAF.** In `SmithReduction.odd_smith_to_leaf`, the input may be any graph of odd degrees with a supplied tour. The theorem gives a builder and decoder, existence of a second tour, and a verifier that accepts exactly the encodings of alternative tours. An accepted word is no longer than the encoded input. Neither the exceptional vertices nor a restriction on degrees beyond oddness enter this direction.

The machine model is a deterministic binary multitape Turing machine. All five functions have polynomial time and space bounds in their encoded input length. The width is unary. Wire and vertex numbers are binary. Adjacency ignores loops and multiplicity, degrees count only declared vertices, and promise proofs occupy no bits.

[Completeness.lean](Completeness.lean) proves the abstract PPA-completeness statements in CSLib Frontier, including `SmithOdd.list_corollary` for ordinary vertex-list answers and the strict two-hub problem. This step uses [Schlesinger's completeness theorem for circuit LEAF](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/Completeness.lean). The direct comparisons cover the reductions and verification bounds. The class terminology and tape-dependent estimates in [MainTheorem.lean](MainTheorem.lean) are outside those two statements.

## Where to read the proof

* [ShortMain](ShortMain.lean) generates the calculation and its visit schedule. [Routes](Routes.lean), [SharedLayout](SharedLayout.lean) and [Share](Share.lean) implement four reads per block with a shared read between successive blocks.
* [FullPassive](FullPassive.lean) checks the wiring. [Openings](Openings.lean) and [ShortComplete](ShortComplete.lean) determine which marked tours survive in the full graph. [PairedTours](PairedTours.lean) removes the mark by joining two copies. A changed tour changes at least one half.
* [DirectMaps](DirectMaps.lean), [EdgeCount](EdgeCount.lean) and [ArbitraryDegree](ArbitraryDegree.lean) give the actual maps, size estimates and a family with growing exceptional degree. [StrictHubs](StrictHubs.lean) proves the strict promise.
* [Rotation](Rotation.lean) and [PivotCount](PivotCount.lean) implement Thomason's suffix rotations and Papadimitriou's local pairing argument. [PathCode](PathCode.lean) reserves zero for the supplied cycle. [PathLeaf](PathLeaf.lean) recovers a different cycle from any other leaf. [Membership](Membership.lean) builds the reverse reduction. [PlainTour](PlainTour.lean) handles the verifier and answer length.

## Reproduce the checks

Use elan with the committed toolchain and manifest. From a fresh checkout on Linux with Bubblewrap available, run the comparison before building anything else.

```sh
lake comparator
lake build
lake env leanchecker --verbose Solution
```

The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to this branch. Registration is separate.

## Provenance

The manuscript and Lean proof were developed together under James Aisenberg's direction. The proof was generated using OpenAI's GPT 6.3 Astra and Anthropic's Fable 5.2 and Opus 5.5. The [metadata](formalization.yaml) describe automation, prior work and the scope of earlier reviews. No independent human peer review is claimed.

This snapshot adapts [the four-read development](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/c9d825fbf7c97c8ff799f4278ac3d8f8edfd9ba2/lean) to Lean modules. It retains 186 unchanged support modules and the core definitions from the [earlier hardness proof](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/3760210dac31da73c08c032327bc171448562a6c). Hajiaghayi's work influenced the treatment of complete records as discussed in the paper. The colored-cube application and its adapted sources are outside this snapshot.

The code is available under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) and [CSLib Frontier's notices](CSLib-Frontier-NOTICE.txt). The paper and films are distributed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
