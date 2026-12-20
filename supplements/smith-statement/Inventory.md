# Breadth-first inventory


For each row the last column lists all project declarations referenced immediately. The first column is distance from the root set in this pass. Labels refer to [the guide](Guide.md). A repeated A label in the B table points back to its original entry. Both generated proof types are on PDF page 11. Within a pass each declaration has exactly one row.


## A · Explicit theorem

| Depth | Guide | Name | Direct project references |
| --- | --- | --- | --- |
| 0 | A0, p. 1 | [`SmithOdd.TwoHubs.all_instances_and_all_tours`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L116-L123) | A1, A2, A3, A4, A5, A6, A7, A8 |
| 1 | A1, p. 3 | [`SmithOdd.Undirected.Input`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/LeafSource.lean#L25) | — |
| 1 | A2, p. 3 | [`SmithOdd.Instance`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L36) | A5, A6 |
| 1 | A3, p. 4 | [`SmithOdd.encSMITH`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L42-L46) | A2, A9, A5, A6, proof for A3 |
| 1 | A4, p. 4 | [`SmithOdd.TwoHubs.Shape`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L13-L16) | — |
| 1 | A5, p. 5 | [`SmithOdd.AllOdd`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L32-L33) | — |
| 1 | A6, p. 5 | [`SmithOdd.IsTour`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L20-L22) | — |
| 1 | A7, p. 6 | [`SmithOdd.Another`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L48-L49) | A2, A6, A5, A8 |
| 1 | A8, p. 6 | [`SmithOdd.tourEdges`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L28-L29) | — |
| 2 | A9, p. 7 | [`SmithOdd.encRaw`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L38-L39) | — |
| 2 | proof for A3 | [`SmithOdd.encSMITH._proof_1`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L42-L46) | A2, A9, A5, A6 |

## B · Four hardness statements

| Depth | Guide | Name | Direct project references |
| --- | --- | --- | --- |
| 0 | B0a, p. 8 | [`SmithOdd.SMITH_odd_ppaHard`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/PPAHardness.lean#L70) | B1 |
| 0 | B0b, p. 8 | [`SmithOdd.TwoHubs.ppaHard`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L91) | B2, B3, B4 |
| 0 | B0c, p. 9 | [`SmithOdd.SMITH_odd_list_ppaHard`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/PPAHardness.lean#L74) | A2, A3, B5 |
| 0 | B0d, p. 9 | [`SmithOdd.TwoHubs.list_ppaHard`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L111) | B2, B3, B5, A2, A4, A5, A6 |
| 1 | B1, p. 10 | [`SmithOdd.PPAHardnessGoal`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/LeafSource.lean#L17) | A2, A3, B6 |
| 1 | B2, p. 10 | [`SmithOdd.TwoHubs.Restricted`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L18) | A2, A4, A5, A6 |
| 1 | B3, p. 11 | [`SmithOdd.TwoHubs.enc`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L20-L22) | B2, A2, A3, A4, A5, A6, proof for B3 |
| 1 | B4, p. 11 | [`SmithOdd.TwoHubs.Problem`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L24) | B2, B6, A2, A4, A5, A6 |
| 1 | A2, p. 3 | [`SmithOdd.Instance`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L36) | A5, A6 |
| 1 | A3, p. 4 | [`SmithOdd.encSMITH`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L42-L46) | A2, A9, A5, A6, proof for A3 |
| 1 | B5, p. 12 | [`SmithOdd.ListAnswer`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/HubVerifier.lean#L63) | A2, A7, B7 |
| 1 | A4, p. 4 | [`SmithOdd.TwoHubs.Shape`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L13-L16) | — |
| 1 | A5, p. 5 | [`SmithOdd.AllOdd`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L32-L33) | — |
| 1 | A6, p. 5 | [`SmithOdd.IsTour`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L20-L22) | — |
| 2 | B6, p. 12 | [`SmithOdd.SMITH_odd`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L52-L54) | A2, A5, A6, A7 |
| 2 | proof for B3 | [`SmithOdd.TwoHubs.enc._proof_1`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/TwoHubs.lean#L20-L22) | B2, A2, A3, A4, A5, A6 |
| 2 | A9, p. 7 | [`SmithOdd.encRaw`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L38-L39) | — |
| 2 | proof for A3 | [`SmithOdd.encSMITH._proof_1`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L42-L46) | A2, A9, A5, A6 |
| 2 | A7, p. 6 | [`SmithOdd.Another`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L48-L49) | A2, A6, A5, A8 |
| 2 | B7, p. 13 | [`SmithOdd.Double.encTour`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/DoublePoly.lean#L19) | — |
| 3 | A8, p. 6 | [`SmithOdd.tourEdges`](https://github.com/jamesaisenberg/Smith_PPA_hard/blob/02936726604a4c24525a723d0c7a179fa1299449/lean/SmithOdd/Problem.lean#L28-L29) | — |

## CSLib Frontier appendix


All directly referenced Frontier declarations appear once, in first-encounter order. Each link goes to the exact version of the library used by the project.

| Entry | Direct import | Source |
| --- | --- | --- |
| C1, p. 16 | [`Turing.MultiTapeTM.ComputableInPolyTime`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Machines/Turing/MultiTape/PolyTime.lean#L62-L66) | PolyTime.lean  ·  62–66 |
| C2, p. 17 | [`Cslib.Complexity.encLeaf`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses.lean#L548-L549) | Subclasses.lean  ·  548–549 |
| C3, p. 17 | [`Cslib.Complexity.Graph`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L99-L104) | Graph.lean  ·  99–104 |
| C4, p. 18 | [`Cslib.Complexity.Leaf`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses.lean#L571-L573) | Subclasses.lean  ·  571–573 |
| C5, p. 18 | [`Cslib.Complexity.CircuitCode`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Circuit/Boolean/EvaluationTime.lean#L142) | EvaluationTime.lean  ·  142 |
| C6, p. 19 | [`Cslib.Complexity.Graph.vertices`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L101) | Graph.lean  ·  101 |
| C7, p. 19 | [`Cslib.Complexity.Graph.induced`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L129-L130) | Graph.lean  ·  129–130 |
| C8, p. 20 | [`Cslib.Complexity.Graph.instDecidableRelInducedAdj`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L221-L222) | Graph.lean  ·  221–222 |
| C9, p. 20 | [`Cslib.Complexity.Graph.toSimpleGraph`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L118-L119) | Graph.lean  ·  118–119 |
| C10, p. 21 | [`Cslib.Complexity.encGraph`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L107-L109) | Graph.lean  ·  107–109 |
| C11, p. 21 | [`Cslib.Complexity.SearchHard`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP.lean#L424-L426) | TFNP.lean  ·  424–426 |
| C12, p. 22 | [`Cslib.Complexity.PPA`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses.lean#L314-L320) | Subclasses.lean  ·  314–320 |
| C13, p. 22 | [`Cslib.Complexity.Graph.decodeVertexList`](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Problems/Graph.lean#L398-L400) | Graph.lean  ·  398–400 |

## Imported constants


Each row is a stopping point. Numbers name the declarations in the guide that use the constant directly. The complete ordered results, including the generated proofs and both passes, are in [dependencies.jsonl](dependencies.jsonl).

| Imported name | Owning module | Used by |
| --- | --- | --- |
| `And` | `Init.Prelude` | A0, A2, A3, A4, A6, A7, proof for A3, B0d, B2, B3, B4, B5, B6, proof for B3 |
| `Bool` | `Init.Prelude` | A0, A3, A9, proof for A3, B3, B4, B5, B6, proof for B3, B7 |
| `Cslib.Complexity.CircuitCode` | `CslibFrontier.Computability.Circuit.Boolean.EvaluationTime` | A1 |
| `Cslib.Complexity.Graph.decodeVertexList` | `CslibFrontier.Computability.Complexity.Problems.Graph` | B6 |
| `Cslib.Complexity.Graph.induced` | `CslibFrontier.Computability.Complexity.Problems.Graph` | A4, A5 |
| `Cslib.Complexity.Graph.instDecidableRelInducedAdj` | `CslibFrontier.Computability.Complexity.Problems.Graph` | A4, A5 |
| `Cslib.Complexity.Graph.toSimpleGraph` | `CslibFrontier.Computability.Complexity.Problems.Graph` | A6 |
| `Cslib.Complexity.Graph.vertices` | `CslibFrontier.Computability.Complexity.Problems.Graph` | A4, A5, A6, B6 |
| `Cslib.Complexity.Graph` | `CslibFrontier.Computability.Complexity.Problems.Graph` | A0, A2, A3, A4, A5, A6, A7, A9, proof for A3, B0d, B2, B3, B4, B6, proof for B3 |
| `Cslib.Complexity.Leaf` | `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses` | A0 |
| `Cslib.Complexity.PPA` | `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses` | B0b, B0c, B0d, B1 |
| `Cslib.Complexity.SearchHard` | `CslibFrontier.Computability.Complexity.Classes.TFNP` | B0b, B0c, B0d, B1 |
| `Cslib.Complexity.encGraph` | `CslibFrontier.Computability.Complexity.Problems.Graph` | A9 |
| `Cslib.Complexity.encLeaf` | `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses` | A0 |
| `Cslib.Encoding.encBits` | `Cslib.Computability.Encoding.Basic` | A0 |
| `Cslib.Encoding.encList` | `Cslib.Computability.Encoding.Basic` | A0, A9, B7 |
| `Cslib.Encoding.encNat` | `Cslib.Computability.Encoding.Basic` | A0, A9, B7 |
| `Cslib.Encoding.encProd` | `Cslib.Computability.Encoding.Basic` | A0, A9 |
| `Cycle.Chain` | `Mathlib.Data.List.Cycle` | A6 |
| `Cycle.ofList` | `Mathlib.Data.List.Cycle` | A6 |
| `DFunLike.coe` | `Mathlib.Basic.FunLike.Basic` | A3, proof for A3, B3, B5, proof for B3 |
| `Eq` | `Init.Prelude` | A4, B5, B6, proof for B3 |
| `Exists` | `Init.Core` | A0, A4, B5 |
| `Finset` | `Mathlib.Data.Finset.Defs` | A0, A7, A8 |
| `Function.Embedding.mk` | `Mathlib.Logic.Embedding.Basic` | A3, B3 |
| `Function.Embedding` | `Mathlib.Logic.Embedding.Basic` | A3, A9, proof for A3, B3, B5, proof for B3, B7 |
| `Function.Injective` | `Init.Data.Function` | proof for A3 |
| `Function.instFunLikeEmbedding` | `Mathlib.Logic.Embedding.Basic` | A3, proof for A3, B3, B5, proof for B3 |
| `HAppend.hAppend` | `Init.Prelude` | A8 |
| `HPow.hPow` | `Init.Prelude` | B6 |
| `Iff` | `Init.Core` | A6 |
| `LE.le` | `Init.Prelude` | A6 |
| `List.Nodup` | `Init.Data.List.Basic` | A6 |
| `List.Subtype.fintype` | `Mathlib.Data.Fintype.Sets` | A4, A5 |
| `List.drop` | `Init.Data.List.Basic` | A8 |
| `List.instAppend` | `Init.Data.List.Basic` | A8 |
| `List.instMembership` | `Init.Data.List.Basic` | A4, A5, A6 |
| `List.length` | `Init.Prelude` | A6, B6 |
| `List.map` | `Init.Prelude` | A8 |
| `List.take` | `Init.Data.List.Basic` | A8 |
| `List.toFinset` | `Mathlib.Data.Finset.Dedup` | A8 |
| `List.zip` | `Init.Data.List.Basic` | A8 |
| `List` | `Init.Prelude` | A0, A2, A3, A4, A5, A6, A7, A8, A9, proof for A3, B0d, B2, B3, B4, B5, B6, proof for B3, B7 |
| `Membership.mem` | `Init.Prelude` | A4, A5, A6 |
| `Monoid.toNPow` | `Mathlib.Algebra.Group.Monoid` | B6 |
| `NPow.toPow` | `Mathlib.Algebra.Group.Monoid` | B6 |
| `Nat.instMonoid` | `Mathlib.Algebra.Group.Nat.Defs` | B6 |
| `Nat.instSemiring` | `Mathlib.Algebra.Ring.Nat` | A5 |
| `Nat` | `Init.Prelude` | A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, proof for A3, B0d, B2, B3, B4, B5, B6, proof for B3, B7 |
| `Ne` | `Init.Core` | A0, A4, A7 |
| `Odd` | `Mathlib.Algebra.Ring.Parity` | A5 |
| `OfNat.ofNat` | `Init.Prelude` | A4, A6, A8, B6 |
| `Prod.fst` | `Init.Prelude` | A0, A2, A3, A7, A8, proof for A3, B0d, B2, B3, B4, B6, proof for B3 |
| `Prod.mk` | `Init.Prelude` | A0 |
| `Prod.snd` | `Init.Prelude` | A0, A2, A3, A7, A8, proof for A3, B0d, B2, B3, B4, B6, proof for B3 |
| `Prod` | `Init.Prelude` | A0, A1, A2, A3, A7, A8, A9, proof for A3, B0d, B2, B3, B4, B6, proof for B3 |
| `Set.instMembership` | `Mathlib.Data.Set.Defs` | A4, A5 |
| `Set` | `Mathlib.Data.Set.Defs` | A4, A5 |
| `SimpleGraph.Adj` | `Mathlib.Combinatorics.SimpleGraph.Basic` | A4, A6 |
| `SimpleGraph.degree` | `Mathlib.Combinatorics.SimpleGraph.Finite` | A4, A5 |
| `SimpleGraph.neighborSet.memDecidable` | `Mathlib.Combinatorics.SimpleGraph.Basic` | A4, A5 |
| `SimpleGraph.neighborSet` | `Mathlib.Combinatorics.SimpleGraph.Basic` | A4, A5 |
| `Subtype.fintype` | `Mathlib.Data.Fintype.Sets` | A4, A5 |
| `Subtype.val` | `Init.Prelude` | A0, A3, A7, proof for A3, B0d, B2, B3, B4, B6, proof for B3 |
| `Subtype` | `Init.Prelude` | A2, A4, A5, B2, proof for B3 |
| `Sym2.instDecidableEq` | `Mathlib.Data.Sym.Sym2` | A8 |
| `Sym2.mk` | `Mathlib.Data.Sym.Sym2` | A8 |
| `Sym2` | `Mathlib.Data.Sym.Sym2` | A0, A7, A8 |
| `Turing.MultiTapeTM.ComputableInPolyTime` | `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` | A0 |
| `instDecidableEqNat` | `Init.Prelude` | A4, A5, A8 |
| `instHAppendOfAppend` | `Init.Prelude` | A8 |
| `instHPow` | `Init.Prelude` | B6 |
| `instLENat` | `Init.Prelude` | A6 |
| `instOfNatNat` | `Init.Prelude` | A4, A6, A8, B6 |
