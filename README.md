# Odd-degree SMITH is PPA-complete

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000108.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000108)

**James Aisenberg** · [Paper](paper/smith.pdf) · [Project website](https://jamesaisenberg.github.io/Smith_PPA_hard/) · [Interactive explorer](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/) · [Lean guide](guide/smith-statement.pdf)

Given a Hamiltonian cycle in a finite simple undirected graph in which every vertex has odd degree, find a second Hamiltonian cycle. Two tours describe the same cycle if they use the same undirected edges. Changing the starting point or reversing the traversal does not count.

We prove PPA-completeness even when every vertex has degree three except two adjacent vertices of equal odd degree greater than three. That common degree can be arbitrarily large. The input does not identify the two vertices. **Is cubic SMITH PPA-complete?** This remains open.

## Follow the construction

[Watch the proof](https://jamesaisenberg.github.io/Smith_PPA_hard/#film) or [work through one input edge](https://jamesaisenberg.github.io/Smith_PPA_hard/#worked-example). The proof film takes about 33 minutes. The example takes about 10.

1. Replace each edge of a circuit LEAF instance by a five-position path. The two darts are incident with their tails and with the edge. A fictitious choice at each leaf completes the pairs of options.
2. Delete those fictitious choices in one public step of a Boolean calculation. Each leaf loses exactly one assignment. Other changes write or erase individual tape bits.
3. A tour chooses a hole on a path. A block with four inputs and 26 contacts implements the Boolean tests. One ring per bit hides each private change. Two neighboring blocks share a read, so the only possible public hole is at position 124.
4. Splice two copies of the marked graph. The cycles now correspond to **ordered pairs of leaves** of the normalized instance. The known pair uses zero twice. A second cycle changes at least one half and reveals an answer.
5. For membership, rotate spanning paths starting with a fixed oriented edge. Pair legal pivots from the outside in. The unpaired middle pivots correspond to closing paths.

In the [one-edge example](python/one-edge.json), the Python compiler uses 127 tape bits, 508 reads and 5,190 commands. Each half has 34,992 vertices. The final graph has **69,984 vertices, 122,216 edges and two hubs of degree 17,243**. The supplied tour represents 00. All three alternatives, 01, 10 and 11, decode to leaf 1. [Follow the ring for bit 68](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/#y) or [download the edge list](explorer/edges.csv).

## From the article to Lean

The [standalone Lean project](lean/README.md) proves both directions, including polynomial time. [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000108&version=1) registered both reductions at [revision `68e6b14`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/68e6b143a7d6b6529775712e6d8a423e065a26b2/Challenge.lean). Start with the [statement guide](guide/README.md) for a breadth-first account of the definitions and the CSLib Frontier boundary.

| Article | Lean entry point |
|---|---|
| Main theorem and corollary | [Completeness.lean](lean/Completeness.lean), especially `SmithOdd.list_corollary` for vertex-list answers |
| §§2–4 · Darts, records and calculation | [ShortIncidence](lean/ShortIncidence.lean), [ShortRecords](lean/ShortRecords.lean), [ShortTape](lean/ShortTape.lean) |
| §§5–7 · The path and its blocks | [PathMain](lean/PathMain.lean), [Routes](lean/Routes.lean), [Products](lean/Products.lean) |
| §§8–10 · Shared read and storage | [Share](lean/Share.lean), [FullPassive](lean/FullPassive.lean), [Openings](lean/Openings.lean) |
| §11 · Recovery, doubling and bounds | [ShortComplete](lean/ShortComplete.lean), [PairedTours](lean/PairedTours.lean), [MainTheorem](lean/MainTheorem.lean) |
| §12 · Membership and totality | [Membership](lean/Membership.lean), [PathLeaf](lean/PathLeaf.lean) |
| §13 · Concrete implementation | [Python](python/README.md), [graph and tours](explorer/README.md), [Lean comparison](checks/README.md) |

The strict two-hub result requires both exceptional degrees to exceed three. The auxiliary `SmithOdd.TwoHubs.ppaComplete` allows degree three at the chosen pair. The size theorem bounds vertices by 1,040p and edges by 1,820p for normalized tape length p. Exact example counts depend on the Python gate layout.

## Reproduce the results

Use Python 3.10 or newer with assertions enabled. The Python checks use the standard library. For the formalization install elan and Bash. Lake reads the pinned toolchain and dependencies from [lean](lean/).

```sh
python3 -B python/construction.py python/one-edge.json --variant ordinary --candidate explorer/tour-01.txt
bash checks/check.sh
(cd lean && bash check.sh)
python3 -B python/compare.py
python3 -B python/compare_records.py
```

[Verification notes](checks/README.md) explain the finite comparisons and full kernel replay. The Lean and Python compilers may choose different lookup circuits. The finite checks do not prove their equivalence.

[Article sources and build](paper/README.md) · [Citation notes](checks/citations/README.md) · [Guide sources](guide/README.md) · [Film scripts, captions and production](film/README.md) · [Pages build and tests](pages/README.md)

## Earlier edition

The [first manuscript](https://hexagonmath.org/2612.05090v1), [original source tree](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/fa664bf706d38a58a358e248c2e295a9d13b68fb) and [earlier site](https://jamesaisenberg.github.io/Smith_PPA_hard/earlier/) use a larger construction. That tree also contains the [colored-cube correspondence](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/fa664bf706d38a58a358e248c2e295a9d13b68fb/lean/ColoredCube.md). The local [statement check](lean/checks/statement.py) compares the raw definitions and hardness theorem statement with those in the [earlier Palomar submission](https://github.com/jamesaisenberg/Smith_PPA_hard/tree/3760210dac31da73c08c032327bc171448562a6c).

## License

Original Lean and Python code, tests, website code, build scripts and rendering tools are licensed under [Apache 2.0](LICENSE). The paper, documentation, figures, narration, films, transcripts and captions are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0). Credit James Aisenberg, *Odd-degree SMITH is PPA-complete*, link to the [project](https://github.com/jamesaisenberg/Smith_PPA_hard) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes.

The earlier edition’s ChevalleyDefs.lean and ChevalleyStatement.lean and their adapted content wherever reproduced are excluded from both project licenses. The independent proof of the colored-cube correspondence remains under Apache 2.0. Third-party material retains its own terms. See [NOTICE](NOTICE), [Lean attribution](lean/NOTICE) and [CSLib Frontier notices](guide/CSLib-Frontier-NOTICE.txt).
