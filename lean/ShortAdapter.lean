import ShortHard

/-! Graph boundary involving only actual valid hub states, their labels, and a
polynomial-time generator. In particular no leaf predicate is assumed in the
geometry interface. -/
namespace SmithOdd.Short
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Undirected Hub
open SmithOdd.Short.Tape

/-- Abstract graph obligations after the center walk has been checked.
The domain consists of normalized inputs. The classifier quantifies over all
codes, up to equality of the corresponding semantic states. -/
structure Layout (M : Networks) where
  wires : Known → Wiring
  place : Known × Name → Code
  phases : Known × Code → Name
  classify : ∀ z d, (state d).Valid (wires z).layout ↔
    ∃ w, Accepted M z w ∧ state d = state (place (z,w))
  inverse : ∀ z d w, Accepted M z w →
    state d = state (place (z,w)) → phases (z,d) = w

namespace Layout
variable {M : Networks} (P : Layout M)

structure Poly (P : Layout M) : Prop where
  wires : Efficient encKnown P.wires
  place : ComputableInPolyTime P.place (encProd encKnown encBits) encCode
  phases : ComputableInPolyTime P.phases (encProd encKnown encCode) encBits

def compiler : Realization where
  wires := P.wires
  emit z s := P.place (z,publicTape M z s)
  read q := (P.phases q).take (leftSize q.1.val)
  exactStates := by
    intro z d
    rw [P.classify]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨s,hs,rfl⟩ := (accepted_iff M z w).mp hw
      exact ⟨s,hs,he⟩
    · rintro ⟨s,hs,he⟩
      exact ⟨_,(accepted_iff M z _).mpr ⟨s,hs,rfl⟩,he⟩
  inverse := by
    intro z d s hs he
    rw [P.inverse z d _ ((accepted_iff M z _).mpr ⟨s,hs,rfl⟩) he]
    exact public_inverse M z s hs

theorem compiler_poly (hp : P.Poly) : P.compiler.Poly :=
  ⟨⟨hp.wires,hp.place.comp (id'.prod (supplied_poly M))⟩,
    read_poly.comp ((ComputableInPolyTime.fst _ _).prod hp.phases)⟩

theorem reduction (hp : P.Poly) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  P.compiler.reduction (P.compiler_poly hp)

theorem hardness (hp : P.Poly) : PPAHardnessGoal :=
  ppaHardness_iff_leaf_reduces.mpr (P.reduction hp)

end Layout
end SmithOdd.Short

#print axioms SmithOdd.Short.Layout.reduction
