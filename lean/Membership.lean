import RotationCost

/-! PPA membership and totality for arbitrary promised inputs.
No hardness result or assumption about how the graph was produced is needed. -/
namespace SmithOdd
open Cslib.Complexity Turing.MultiTapeTM

namespace Rotate

theorem A_width : PreservesWidth width A := preserves _
theorem B_width : PreservesWidth width B := preserves _

theorem reduction : SearchReducible encSMITH encSMITH SMITH_odd (leafRel width A B) := by
  refine SearchReducible.of_isTotalSearch (isTotalSearch_leafRel A_width B_width)
    (f:=id) (g:=fun z => certificate (G z.1).vertices (read z.1 z.2).1)
    .id' (certificate_poly.comp ((ComputableInPolyTime.fst encSMITH encBits).prod read_cost.fst')) ?_
  intro x w hw
  exact certificate_ok (answer hw)

theorem to_circuit_leaf : SearchReducible encSMITH encLeaf SMITH_odd Leaf :=
  reduction.trans (leafRel_searchReducible_Leaf width_cost A_cost B_cost A_width B_width)

end Rotate

theorem SMITH_odd_mem_PPA : SMITH_odd ∈ PPA encSMITH :=
  Rotate.reduction.mem_PPA SMITH_odd_mem_FNP
    (leafRel_mem_PPA Rotate.width_cost Rotate.A_cost Rotate.B_cost Rotate.A_width Rotate.B_width)

/-- Every graph with the promised input data has another undirected cycle. -/
theorem another_tour (x : Instance) : ∃ p, Another x p :=
  totality_iff.mp (mem_TFNP.mp (PPA_subset_TFNP SMITH_odd_mem_PPA)).2 x

end SmithOdd

#print axioms SmithOdd.SMITH_odd_mem_PPA
#print axioms SmithOdd.another_tour
#print axioms SmithOdd.Rotate.to_circuit_leaf
