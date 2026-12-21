import Openings

/-! Unconditional graph theorem for the four-read construction.
This file instantiates the diagram interface on the actual wire lists.
The proof of hardness does not invoke the previous graph reduction. -/
namespace SmithOdd.Short.Geometry
open Hub Undirected Cslib.Complexity Turing.MultiTapeTM Short.Tape

variable (M : Networks)

def diagram (z : Known) : Diagram M z := assemble (links M z) (openings M z)
def realization : Short.Layout M := layout (diagram M)

theorem graph_cost : (realization M).Poly :=
  cost (diagram M) (skeleton_cost M) (bridges_cost M)

theorem graph_exact (z : Known) (d : Hub.Code) :
    (state d).Valid (wires M z).layout ↔
      ∃ w, Accepted M z w ∧ state d = state (place M (z,w)) :=
  (diagram M z).classify d

noncomputable def marked_equiv (z : Known) :
    {u // goodLeaf z.val u} ≃ (realization M).markedEdges z := leafTours (diagram M) z

include M in
theorem graph_reduction : SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  (realization M).reduction (graph_cost M)

include M in
theorem restricted_reduction : SearchReducible encLeaf TwoHubs.enc Leaf TwoHubs.Problem := by
  have hp := (realization M).compiler_poly (graph_cost M)
  exact leaf_reduces_find.trans (((realization M).compiler.search hp).trans
    (TwoHubs.family _ hp.wiring))

theorem leaf_reduces : SearchReducible encLeaf encSMITH Leaf SMITH_odd := by
  obtain ⟨M⟩ := uniform
  exact graph_reduction M

theorem ppaHard : PPAHardnessGoal :=
  ppaHardness_iff_leaf_reduces.mpr leaf_reduces

theorem twoHubHard : SearchHard @PPA TwoHubs.enc TwoHubs.Problem := by
  obtain ⟨M⟩ := uniform
  exact Leaf_searchComplete.2.trans (restricted_reduction M)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.graph_cost
#print axioms SmithOdd.Short.Geometry.graph_exact
#print axioms SmithOdd.Short.Geometry.marked_equiv
#print axioms SmithOdd.Short.Geometry.leaf_reduces
#print axioms SmithOdd.Short.Geometry.ppaHard
#print axioms SmithOdd.Short.Geometry.twoHubHard
