# A Lean proof of the colored-cube correspondence

[CubeCorrespondence.lean](SmithOdd/CubeCorrespondence.lean) derives the full [statement of Lemma 4.1](SmithOdd/ChevalleyStatement.lean) in Mohammad Hajiaghayi’s [*Quadratic Chevalley over the Binary Field Is PPA-Complete*](https://hexagonmath.org/2612.03067v1). The construction uses the logical schedule from the odd-degree SMITH proof. The graph reduction does not depend on the colored cube.

```lean
import SmithOdd.CubeCorrespondence

example : UL.S_lem_4_1 :=
  SmithOdd.CubeFormula.colored_cube_correspondence
```

A LEAF instance specifies an arbitrary known leaf. The theorem constructs a cube in polynomial time, gives a polynomial bound on each formula’s node count, and supplies polynomial-time maps in both directions. It proves all the event conditions, including the syntactic absence of the tested coordinate from its edge formula. The maps are inverse on all leaves and marks, including the known leaf, for both bit strings and points over the binary field.

## How the proof works

For a schedule with $b$ data bits, use a tag, $b$ unary clock bits and the data. The $b+1$ clock layers separate the successive changes. On layer $j$ the incoming and outgoing clock edges have indicators $P_j$ and $P_{j+1}$. The third possible event is present exactly when those values differ. It is a private data edge or the public mark. This gives zero or two events. Alternating the two clock colors and reserving the third color for the remaining directions and the mark gives distinct colors at every occupied point. Lean numbers layers from zero, so the public layer is 2, called layer 3 in the [article](../paper/smith.tex).

| Step | Where to read |
|---|---|
| Prove the clock rules for an abstract schedule, including unused clock words | [ColoredCube](SmithOdd/ColoredCube.lean) |
| Derive that schedule from the SMITH program and prove independence for the selector and all other private changes | [ColoredBook](SmithOdd/ColoredBook.lean) |
| Identify all marks and prove the bit-string algorithms for the normalized LEAF convention | [ColoredMarks](SmithOdd/ColoredMarks.lean) |
| Supply the paper’s one-circuit input interface. Split its output into two candidates and swap the supplied name with zero. Prove the normalized neighbor rule agrees, even with duplicate candidates, self-loops and one-way proposals | [CubeLeaf](SmithOdd/CubeLeaf.lean) |
| Construct formula trees, erase the tested input by substitution, prove field semantics, and bound the node count | [CubeFormula](SmithOdd/CubeFormula.lean), [CubeBookFormula](SmithOdd/CubeBookFormula.lean) |
| Check that serialization agrees with the paper’s assignment functions and transport the bijection | [CubeWords](SmithOdd/CubeWords.lean) |
| Emit the prefix tokens, colors and entire encoded cube in polynomial time | [CubeStartPoly](SmithOdd/CubeStartPoly.lean), [CubeCompile](SmithOdd/CubeCompile.lean) |
| Assemble Lemma 4.1 and exhibit the equivalence on subtypes | [CubeCorrespondence](SmithOdd/CubeCorrespondence.lean) |

In the final module, `Loader.events` relates every formula event to the schedule at every cube point. `Loader.leafEquiv` gives the explicit equivalence of leaves and marked bit strings. `Loader.other_leaf_iff` says that a mark differs from the supplied mark exactly when its decoded leaf differs from the supplied leaf. The main theorem supplies all the required uniform circuit families internally.

The proof here stops at the colored cube. It does not formalize the later reduction to quadratic equations.

## Source correspondence

**License exception.** The two files below, `ChevalleyDefs.lean` and `ChevalleyStatement.lean`, are excluded in full from the project's Apache 2.0 and CC BY 4.0 licenses. See [NOTICE](../NOTICE). The original proof in [CubeCorrespondence.lean](SmithOdd/CubeCorrespondence.lean) is licensed under [Apache 2.0](../LICENSE).

The reference is [Hajiaghayi’s Lean archive](https://github.com/hajiaghayi/Chevalley/blob/2274d68e74eb26163e12b303d91985d1b653106c/QuadraticChevalley-explorer.zip) at commit `2274d68e74eb26163e12b303d91985d1b653106c`. Its Lean toolchain is 4.36.0-rc2. This project uses 4.37.0-rc2 and the CSLib Frontier revision in [lakefile.toml](lakefile.toml).

* [ChevalleyDefs](SmithOdd/ChevalleyDefs.lean) takes the assignment, LEAF and encoding declarations from `UL/Def/def_3_0.lean` and the definitions in `UL/Def/def_4_0.lean`, including proofs that the encodings are injective. The port narrows imports, uses the Lean module header, omits comments, uses `encProd` for `encPair` and drops one unused `and_true` simplification in an injectivity proof.
* [ChevalleyStatement](SmithOdd/ChevalleyStatement.lean) retains the full body of `UL/Stmt/lem_4_1.lean` with the product encoder name updated. The archive’s proof of the lemma is never imported.
* [check_cube_source.py](check_cube_source.py) checks the archive digest and compares those declarations, allowing the documented edits. This is a source comparison. It does not assert that the two pinned versions of all dependencies are identical.

## Reproduce the checks

From the Lean project directory, with the dependencies in [lake-manifest.json](lake-manifest.json) available, run

```sh
export LEAN_NUM_THREADS=1
lake build SmithOdd.CubeCorrespondence
lake env lean -DautoImplicit=false CubeCheck.lean
lake env lean -DautoImplicit=false ColoredCheck.lean
lake env leanchecker --verbose SmithOdd.ChevalleyDefs SmithOdd.ChevalleyStatement \
  SmithOdd.ColoredCube SmithOdd.ColoredBook SmithOdd.ColoredMarks SmithOdd.CubeFormula \
  SmithOdd.CubeBookFormula SmithOdd.CubeStartPoly SmithOdd.CubeLeaf SmithOdd.CubeWords \
  SmithOdd.CubeCompile SmithOdd.CubeCorrespondence
```

[CubeCheck.lean](CubeCheck.lean) tests the exact theorem type and prints the axioms. [Verification output](Cube-verification.txt) records the build, the printed statements, the axiom audit and the kernel replay of the twelve modules. To check the port against a downloaded copy of the pinned archive, run

```sh
python3 check_cube_source.py /path/to/QuadraticChevalley-explorer.zip
```
