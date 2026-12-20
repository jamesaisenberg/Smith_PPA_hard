# Lean 4 development

Start with [TwoHubs.lean](SmithOdd/TwoHubs.lean), especially `SmithOdd.TwoHubs.all_instances_and_all_tours`. It states the result directly for lists of vertices. [Audit.lean](Audit.lean) checks the exported types, prints the graph and answer conventions, and reports the axioms of six results. See [the recorded output](../checks/lean.txt).

## Build

Install [elan](https://github.com/leanprover/elan) with Lean and Lake on the path. From this directory run

```sh
sh check.sh
```

The pinned toolchain is Lean 4.37.0-rc2. The [manifest](lake-manifest.json) pins CSLib Frontier and its dependencies. A first build downloads dependencies and may take substantial time and disk space. The script defaults to one Lean thread. To inspect individual steps, run

```sh
export LEAN_NUM_THREADS=1
lake build SmithOdd
lake env lean -DautoImplicit=false Example.lean
lake env lean -DautoImplicit=false Audit.lean
lake env leanchecker --verbose SmithOdd
```

[SmithOdd.lean](SmithOdd.lean) imports just the two top-level modules and their dependencies. There are 229 library source modules below it. Diagnostic and example files stay outside the library. [Example.lean](Example.lean) evaluates both incidence tables on the article's nine records, checks the left flags and tests width zero. These are regression tests. The proofs do not rely on the example.

## Reading the theorem

* [Problem](SmithOdd/Problem.lean) defines the finite graph promise, `IsTour`, `tourEdges`, `Another` and the bit-witness relation `SMITH_odd`. An instance contains a tour and a proof of odd degrees. The proof carries no input bits.
* [LeafSource](SmithOdd/LeafSource.lean) uses CSLib Frontier's `Leaf`. An even degree at zero makes zero itself an answer. Otherwise zero is the given leaf and an answer is any other leaf.
* [PPAHardness](SmithOdd/PPAHardness.lean) supplies `SmithOdd.SMITH_odd_ppaHard` and `SmithOdd.SMITH_odd_list_ppaHard` via Frontier's `Leaf_searchComplete`. The letter sequence `PPAD` in earlier interface lemmas in Problem refers to a separate weaker goal.
* [TwoHubs](SmithOdd/TwoHubs.lean) strengthens the output type. `Shape` quantifies over adjacent vertices of equal degree, allowing both to be cubic. The original `Instance` supplies oddness. Both `ppaHard` and `list_ppaHard` retain the unrestricted solution relation.
* [ColoredCube](ColoredCube.md) documents the port of the upstream definitions and exact proposition, the independent proof of that proposition and the source comparison. For the graph theorem alone, build `SmithOdd.TwoHubs`.

The [article](../paper/smith.pdf) and the [reading map](../README.md) organize the intervening lemmas by proof stage. The public event numbered 3 in the article has index 2 in Lean. Phase 1 in the article means keeping edge (0, 1). The alternating omission bit in `Ring.alt` is its complement.
