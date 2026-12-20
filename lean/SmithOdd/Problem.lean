module

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
Definitions for odd-degree SMITH and the reduction criterion.
See `SmithOdd.TwoHubs` for the restricted PPA-hardness theorem.
-/

@[expose] public section

namespace SmithOdd

open Cslib.Complexity Turing.MultiTapeTM

/-- A tour lists each declared vertex once, without repeating its start. -/
def IsTour (G : Graph) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ 3 ≤ p.length ∧
    (p : Cycle ℕ).Chain G.toSimpleGraph.Adj

theorem hasTour_iff (G : Graph) : (∃ p, IsTour G p) ↔ G ∈ HamCycle :=
  (mem_HamCycle_iff (G := G)).symm

/-- Include the closing edge and forget both order and traversal direction. -/
def tourEdges (p : List ℕ) : Finset (Sym2 ℕ) :=
  ((p.zip (p.drop 1 ++ p.take 1)).map (fun e => s(e.1, e.2))).toFinset

/-- Count neighbors in the finite simple graph of declared vertices. -/
def AllOdd (G : Graph) : Prop :=
  ∀ v : {v // v ∈ G.vertices}, Odd (G.induced.degree v)

/-- The input promise is part of the instance type. -/
abbrev Instance := {x : Graph × List ℕ // AllOdd x.1 ∧ IsTour x.1 x.2}

abbrev encRaw : (Graph × List ℕ) ↪ List Bool :=
  encProd encGraph (encList encNat)

/-- Encode the data only. Proofs of the promise add no bits. -/
def encSMITH : Instance ↪ List Bool where
  toFun x := encRaw x.val
  inj' := by
    intro x y h
    exact Subtype.ext (encRaw.injective h)

def Another (x : Instance) (p : List ℕ) : Prop :=
  IsTour x.val.1 p ∧ tourEdges p ≠ tourEdges x.val.2

/-- Use Frontier's vertex-list decoder with an exact polynomial length bound. -/
def SMITH_odd (x : Instance) (w : List Bool) : Prop :=
  w.length = x.val.1.vertices.length ^ 2 ∧
    Another x (Graph.decodeVertexList x.val.1.vertices w)

/-- The bound counts bits of the encoded instance, including its supplied tour. -/
theorem witness_length_le {x : Instance} {w : List Bool} (h : SMITH_odd x w) :
    w.length ≤ (encSMITH x).length ^ 2 := by
  have hv : x.val.1.vertices.length ≤ (encSMITH x).length :=
    x.val.1.length_vertices_le_encGraph.trans
      (length_le_encProd_left encGraph (encList encNat) x.val)
  rw [h.1]
  exact Nat.pow_le_pow_left hv 2

/-- The certificate bound in the form used by Frontier's definition of FNP. -/
theorem polyBalanced_SMITH_odd : PolyBalanced encSMITH (searchGraph SMITH_odd) := by
  refine polyBalanced_searchGraph_iff.mpr ⟨Polynomial.X ^ 2, ?_⟩
  intro x w h
  rw [Polynomial.eval_pow, Polynomial.eval_X]
  exact witness_length_le h

/-- The bit certificate represents precisely the existence of another tour. -/
theorem hasWitness_iff (x : Instance) :
    (∃ w, SMITH_odd x w) ↔ ∃ p, Another x p := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Graph.decodeVertexList x.val.1.vertices w, hw.2⟩
  · rintro ⟨p, hp⟩
    obtain ⟨w, hw, he⟩ := Graph.exists_decodeVertexList_eq
      (V := x.val.1.vertices) (p := p) (n := x.val.1.vertices.length)
      hp.1.1 hp.1.2.1 le_rfl
    refine ⟨w, ?_⟩
    unfold SMITH_odd
    refine ⟨hw, ?_⟩
    rw [he]
    exact hp

/-- The directed analogue of the PPA-hardness statement. -/
def HardnessGoal : Prop := SearchHard @PPAD encSMITH SMITH_odd

/-- Frontier supplies the PPAD-complete source and hardness transfer.
The full graph construction and both polynomial-time bounds belong in h. -/
theorem SMITH_odd_ppadHard_of_reduction
    (h : SearchReducible encEndOfLine encSMITH EndOfLine SMITH_odd) :
    SearchHard @PPAD encSMITH SMITH_odd :=
  EndOfLine_searchComplete.2.trans h

/-- Hardness is equivalent to a reduction from circuit EndOfLine. -/
theorem hardness_iff_endOfLine_reduces :
    HardnessGoal ↔ SearchReducible encEndOfLine encSMITH EndOfLine SMITH_odd :=
  ⟨fun h => h encEndOfLine EndOfLine EndOfLine_searchComplete.1,
    SMITH_odd_ppadHard_of_reduction⟩

/-- It suffices to prove existence of a second tour on the image of the
reduction. This avoids using the full parity theorem as a premise. -/
theorem reduction_of_maps {α : Type} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (f : α → Instance) (g : α × List Bool → List Bool)
    (hf : ComputableInPolyTime f enc encSMITH)
    (hg : ComputableInPolyTime g (encProd enc encBits) encBits)
    (hex : ∀ a u, R a u → ∃ p, Another (f a) p)
    (hsound : ∀ a w, SMITH_odd (f a) w → R a (g (a, w))) :
    SearchReducible enc encSMITH R SMITH_odd := by
  refine ⟨f, g, hf, hg, ?_, hsound⟩
  intro a ha
  obtain ⟨u, hu⟩ := mem_searchDomain.mp ha
  exact mem_searchDomain.mpr ((hasWitness_iff (f a)).mpr (hex a u hu))

end SmithOdd

namespace SmithOdd

open Cslib.Complexity

/-- Totality is a separate assertion about arbitrary promised inputs. -/
def TotalityGoal : Prop := IsTotalSearch SMITH_odd

theorem totality_iff : TotalityGoal ↔ ∀ x : Instance, ∃ p, Another x p :=
  forall_congr' hasWitness_iff

end SmithOdd
