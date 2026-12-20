import SmithOdd.CubeBookFormula
import SmithOdd.ColoredMarks

/-! Convert the paper's two-output-block LEAF to the Frontier convention.
Relabel by a transposition so that the designated leaf is the all-zero word.
This preserves the set of *all* leaves, including the designated one. -/
namespace SmithOdd.CubeFormula
open Undirected UL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def relabel (a : LeafInstance) := Equiv.swap a.v0 (zeroVertex a.s)

variable (a : LeafInstance) (u : Name)

@[simp] theorem twice : relabel a (relabel a u) = u := Equiv.swap_apply_self _ _ _
@[simp] theorem at_known : relabel a a.v0 = zeroVertex a.s := Equiv.swap_apply_left _ _

theorem relabel_length (h : u.length = a.s) : (relabel a u).length = a.s := by
  rw [relabel, Equiv.swap_apply_def]
  split_ifs
  · exact length_zeroVertex _
  · exact a.v0_isLeaf.1
  · exact h

def cand (k : Bool) :=
  if k then leafRawCand2 a.s a.circuit u else leafRawCand1 a.s a.circuit u

theorem cand_length (k : Bool) : (cand a u k).length = a.s := by
  unfold cand leafRawCand1 leafRawCand2
  split <;> simp only [List.length_take,List.length_drop,length_evalCircuitCode] <;> omega

theorem fields : ComputableInPolyTime (fun a => (a.s,a.circuit,a.v0)) encLeafInstance
    (encProd encUnary (encProd Cslib.Circuits.Boolean.encCode encBits)) :=
  (ComputableInPolyTime.id' (encIn := encLeafInstance)).of_enc_eq fun _ => rfl

theorem relabel_poly {α : Type} {enc : α ↪ List Bool} {A : α → LeafInstance} {U : α → Name}
    (ha : ComputableInPolyTime A enc encLeafInstance) (hu : ComputableInPolyTime U enc encBits) :
    ComputableInPolyTime (fun x => relabel (A x) (U x)) enc encBits := by
  have hz := computableInPolyTime_zeroVertex_comp (fields.fst'.comp ha)
  have hv := fields.snd'.snd'.comp ha
  simp only [relabel,Equiv.swap_apply_def]
  exact ite_decide (hu.decide_eq' hv) hz (ite_decide (hu.decide_eq' hz) hv hu)

def lookup (k : Bool) (p : LeafInstance × Name) :=
  relabel p.1 (cand p.1 (relabel p.1 p.2) k)

theorem lookup_poly (k : Bool) : ComputableInPolyTime (lookup k)
    (encProd encLeafInstance encBits) encBits := by
  have ha := ComputableInPolyTime.fst encLeafInstance encBits
  have hw := fields.fst'.comp ha
  have hn := unary_mul.comp ((ComputableInPolyTime.const 2).prod hw)
  have he := computableInPolyTime_evalCircuitCode hn (fields.snd'.fst'.comp ha)
    (relabel_poly ha (.snd _ _))
  cases k
  · exact relabel_poly ha (bitsTakeWithInput he hw)
  · exact relabel_poly ha (bitsDropWithInput he hw)

structure Loader where
  c : Bool → LeafInstance → CircuitCode
  poly : ∀ k, ComputableInPolyTime (c k) encLeafInstance Cslib.Circuits.Boolean.encCode
  correct : ∀ k (a : LeafInstance) (u : Name), u.length = a.s →
    evalCircuitCode a.s (c k a) u = lookup k (a,u)

theorem loader : Nonempty Loader := by
  have hl (k : Bool) (a : LeafInstance) (u : Name) (_ : u.length = a.s) :
      (lookup k (a,u)).length = a.s := relabel_length a _ (cand_length _ _ _)
  choose c hc he using fun k => exists_uniformCircuitCodes fields.fst' fields.fst'
    (lookup_poly k) (hl k)
  refine ⟨⟨c,hc,fun k a u h => ?_⟩⟩
  unfold evalCircuitCode
  rw [he k a u h,padBits_of_length_eq (hl k a u h)]

private theorem degree_two (x y : Name) (p : Name → Bool) :
    ((([x,y].filter (fun v => decide (v ≠ u))).dedup).filter p).length = 1 ↔
      ((decide (u ≠ x) && p x) != ((decide (u ≠ y) && p y) && decide (y ≠ x))) = true := by
  by_cases h : x = y
  · subst y
    by_cases h : u = x <;> cases hp : p x <;> simp_all [ne_comm]
  by_cases hx : u = x <;> by_cases hy : u = y <;> cases hp : p x <;> cases hq : p y <;>
    simp_all [ne_comm]

namespace Loader
variable (L : Loader)
def rawInput : Input := (a.s,L.c false a,L.c true a)

theorem first (h : u.length = a.s) :
    fstN (L.rawInput a,relabel a u) = relabel a (cand a u false) := by
  simp only [fstN,rawInput,L.correct _ _ _ (relabel_length a u h),lookup,twice]

theorem second (h : u.length = a.s) :
    sndN (L.rawInput a,relabel a u) = relabel a (cand a u true) := by
  simp only [sndN,rawInput,L.correct _ _ _ (relabel_length a u h),lookup,twice]

theorem edge (h : u.length = a.s) (k : Bool) :
    undirectedEdge fstN sndN (L.rawInput a) (relabel a u) (relabel a (cand a u k)) =
      (decide (u ≠ cand a u k) && decide (u ∈ leafRawNeighbors a.s a.circuit (cand a u k))) := by
  rw [undirectedEdge, L.first a u h, L.second a u h, L.first a _ (cand_length _ _ _),
    L.second a _ (cand_length _ _ _)]
  cases k <;> simp [leafRawNeighbors, cand, eq_comm]

theorem odd_iff (h : u.length = a.s) :
    oddAt (L.rawInput a) (relabel a u) = true ↔ a.IsLeaf u := by
  rw [oddAt,hasOddDegree,L.first a u h,L.second a u h,L.edge a u h,L.edge a u h]
  simp only [LeafInstance.IsLeaf,IsLeafVertex,h,true_and,leafVertexDegree,leafNormalizedNeighbors,
    ne_eq,Equiv.apply_eq_iff_eq]
  exact (degree_two u (cand a u false) (cand a u true)
    (fun v => decide (u ∈ leafRawNeighbors a.s a.circuit v))).symm

def adapt : Known :=
  ⟨L.rawInput a, by
    have h := (L.odd_iff a _ a.v0_isLeaf.1).mpr a.v0_isLeaf
    rw [at_known] at h
    exact h⟩

theorem adapt_poly : ComputableInPolyTime L.adapt encLeafInstance encKnown :=
  (fields.fst'.prod ((L.poly false).prod (L.poly true))).of_enc_eq fun _ => rfl

theorem transport (hu : a.IsLeaf u) : ColoredBook.IsLeaf (L.adapt a) (relabel a u) :=
  ⟨relabel_length a u hu.1,(L.odd_iff a u hu.1).mpr hu⟩

theorem back (hu : ColoredBook.IsLeaf (L.adapt a) u) : a.IsLeaf (relabel a u) := by
  apply (L.odd_iff a _ (relabel_length a u hu.1)).mp
  rw [twice]
  exact hu.2

end Loader
end SmithOdd.CubeFormula
