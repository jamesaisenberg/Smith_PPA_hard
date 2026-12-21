# Odd-degree SMITH via four reads

This Lean 4 project proves **PPA-completeness** in both directions for the simplified construction in James Aisenberg’s *Odd-degree SMITH is PPA-complete*. Start with [Completeness.lean](Completeness.lean), [the quantitative reduction](MainTheorem.lean) or [the explicit input and output definitions](RawStatement.lean).

| Result | Declaration |
| --- | --- |
| Ordinary odd-degree SMITH | `SmithOdd.SMITH_odd_ppaComplete` |
| Two adjacent vertices of the same odd degree, all others cubic | `SmithOdd.TwoHubs.ppaComplete` |
| Exactly two vertices of degree greater than three, still adjacent and of equal degree | `SmithOdd.StrictHubs.ppaComplete` |
| Ordinary and strict two-hub problems with vertex-list answers | `SmithOdd.list_corollary` |
| Every promised input has another tour | `SmithOdd.another_tour` |

These statements use CSLib Frontier’s `SearchComplete @PPA` and the [promised input type](SmithOdd/Problem.lean). The two exceptional vertices are never supplied to the solver. The default answer is a polynomially bounded bit certificate for a vertex list. [PlainTour](PlainTour.lean) proves completeness with the encoded vertex list itself as the answer. [StrictHubs](StrictHubs.lean) gives the stricter degree promise in both conventions.

## What the theorem says

One polynomial-time builder and one polynomial-time decoder work for every circuit LEAF input. A pair of distinct strings is adjacent if each proposes the other. If zero has even degree, zero itself is a solution. This convention also covers width zero. The builder always supplies a Hamiltonian cycle of an odd-degree graph and proves the existence of another. Every cycle with a different unordered edge set yields an answer. The closing edge counts, so rotations and traversal reversals give the same answer.

In `SmithOdd.Short.Geometry.main` let `p` be the tape length after normalization. The graph has at most `1040p` vertices and `1820p` edges. Two adjacent vertices have the same odd degree, at least `108p`. Every other vertex has degree three. The theorem also gives a family on which the exceptional degree exceeds every fixed bound. Linearity here refers to the tape length. The time and space bounds use the lengths of encoded inputs.

## From the paper to the proof

The identifiers below are in `SmithOdd.Short.Geometry` unless qualified.

| Paper argument | Where to read |
| --- | --- |
| Circuit proposals, records, public change and visit schedule | [ShortMain](ShortMain.lean) collects the uniform construction. [PathMain](PathMain.lean) isolates position 124 when passive data are supplied. |
| Four signals, 26 contacts and the read shared by Y and X | [Routes](Routes.lean), [SharedLayout](SharedLayout.lean), [Share](Share.lean), [CompactChain](CompactChain.lean) |
| Actual fixed wiring and passive phases | [FullPassive](FullPassive.lean) proves `links` and `full_test`. [PhaseIO](PhaseIO.lean) implements writing and recovering the phases. |
| Opening a child ring in the whole graph | [Openings](Openings.lean) lifts the local colorings. [ActiveTest](ActiveTest.lean) and [Interface](Interface.lean) show that a connected tour cannot take such a hole. Extra closed components cannot turn a failure into a success. |
| All valid states and all marked tours | [ShortComplete](ShortComplete.lean) assembles both cases on the actual wire lists. See `graph_exact`, `marked_equiv`, `ppaHard` and `twoHubHard`. |
| Removing the mark | [PairedTours](PairedTours.lean) proves `doubled_equiv`. Undirected edge sets of doubled tours correspond bijectively to ordered pairs of normalized leaves. The projections in [DoubleTour](SmithOdd/DoubleTour.lean) recover a changed half. |
| Exact counts and unbounded degree | [Dimensions](Dimensions.lean), [EdgeCount](EdgeCount.lean), [ArbitraryDegree](ArbitraryDegree.lean) |
| Uniform construction and decoding | [DirectMaps](DirectMaps.lean) defines `build` and `decode`. [MainTheorem](MainTheorem.lean) gives all bounds and correctness for those same maps. |
| Encodings | [RawStatement](RawStatement.lean) proves `SmithReduction.leaf_to_odd_smith` with explicit lists and machine bounds. [ListVersion](ListVersion.lean) and [HubVerifier](SmithOdd/HubVerifier.lean) cover ordinary vertex-list answers and the polynomially balanced bit certificate. |

The equivalences use classical choice to select representatives of edge sets. The polynomial-time builder and decoder act directly on lists. The construction permits large degrees at the two hubs. It leaves cubic SMITH open. The formalization makes no claim of literal equality with a separate Python implementation.

## Membership for every promised graph

[Rotation](Rotation.lean) and [PivotCount](PivotCount.lean) implement Thomason’s suffix rotation and Papadimitriou’s local pairing argument. Fix the first oriented edge of the supplied tour. A port is a spanning path starting with this edge together with a legal pivot. One neighbor reverses the suffix after that pivot. The second pairs the first legal pivot with the last, the second with the penultimate, and so on. A central pivot is fixed exactly when the number of pivots is odd. This happens exactly when the path closes. Since self-proposals do not give edges, these central pivots are precisely the leaves.

[PathCode](PathCode.lean) reserves the all-zero name for the supplied tour’s central pivot. Every other valid name starts with one. The name has `m² + m + 1` bits for an input vertex list of length `m`, allowing repeated declarations. [PathLeaf](PathLeaf.lean) checks that re-encoding recovers the name, isolates invalid strings and proves that another leaf gives a different edge set. The article uses this same pairing and naming convention. [RotationCost](RotationCost.lean) proves polynomial time for both neighbor functions. [Membership](Membership.lean) gives the reverse search reduction to circuit LEAF and the membership theorem independently of the hardness proof.

See Thomason (1978), pp. 260–261, and Papadimitriou (1994), pp. 500, 505 and 516, as cited in the paper. The library result [Leaf_searchComplete](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/Completeness.lean) supplies circuit LEAF completeness.

## Check locally

Install elan, Bash and Python 3. This is a standalone Lake project. The toolchain file pins Lean 4.37.0-rc2. Lake fetches the external dependencies from the committed manifest on the first build. An existing checkout of the previous proof is unnecessary. Run from the project root.

```sh
bash check.sh
bash checks/replay.sh --all
```

The first command builds with one Lean worker, runs [the axiom and import audit](checks/Check.lean), checks statement digests and replays the main modules with Lean’s `leanchecker`. The second replays every project module against its imports. The [build](checks/build.log), [audit](checks/audit.log) and [kernel replay](checks/replay-all.log) logs record the local checks. The full replay log covers all 319 modules. External dependencies were available from a local cache. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit rejects accidental imports of the old graph reduction. For the build alone use `LEAN_NUM_THREADS=1 lake build`.

[The reference statement](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/3760210dac31da73c08c032327bc171448562a6c/Challenge.lean) fixes the raw definitions and the theorem type. To compare these two excerpts directly, run `python3 checks/statement.py /path/to/Challenge.lean`. This checks the reference file digest and compares the source text. It is separate from kernel checking and from any external registration or comparison service.

The 186 supporting modules under `SmithOdd/` are unchanged from that revision. The 133 top-level modules are listed in `order`. The earlier hardness theorem and its proof are excluded. See [NOTICE](NOTICE), [LICENSE](LICENSE) and [CSLib Frontier notices](CSLib-Frontier-NOTICE.txt).
