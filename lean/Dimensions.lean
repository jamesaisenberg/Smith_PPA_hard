import ReadInventory
import RingRules

/-! A concrete polynomial-time allocation. Use the Board coordinates
from the original development solely as an injective numbering. Position
k on the root row has path number k+1. The new graph *opens* this row
at the seam instead of using a cyclic root. -/
namespace SmithOdd.Short.Geometry
open Undirected Pairing Pairing.Net Steps Visits Cslib.Complexity Hub
open Turing.MultiTapeTM ComputableInPolyTime
open SmithOdd.Short.Tape

variable (M : Networks) (z : Known)
def L := (Slots.commands M z).length
def R := 2 * L M z + 2
def child (a : ℕ) := (markers M z).idxOf a + 1
def extent (a : ℕ) := if a = 0 then R M z else n M z (child M z a)
def r := R M z + 1 + ((ids M z).map (n M z)).sum
def f := r M z + 1 - 4 * Tape.size M z

theorem commands_eq : L M z = 39 * Tape.size M z + 95 * width z.val + 47 :=
  (Slots.root_trace M z (v := fun _ => false) rfl).2.2.2.1.trans (length_script M z)

theorem long : 125 ≤ R M z := by
  have h := equations M z
  rw [R,commands_eq]; omega

theorem mark_bound {i : ℕ} (hi : i ∈ ids M z) :
    0 < mark M z i ∧ mark M z i + 1 < R M z := by
  have ha : index M z i < L M z := index_lt M z ((id_iff M z i).mp hi).2
  unfold mark R; omega

theorem marker_iff (a : ℕ) :
    a ∈ markers M z ↔ ∃ i ∈ ids M z, mark M z i = a := by
  simp only [mem_markers,id_iff,and_assoc]

theorem mark_mem {i : ℕ} (hi : i ∈ ids M z) : mark M z i ∈ markers M z :=
  (marker_iff M z _).mpr ⟨_,hi,rfl⟩

theorem child_mark {i : ℕ} (hi : i ∈ ids M z) : child M z (mark M z i) = i := by
  have h := List.getElem?_idxOf (mark_mem M z hi)
  have hx : (markers M z).idxOf (mark M z i) < Tape.size M z := by
    have := List.idxOf_lt_length_iff.mpr (mark_mem M z hi)
    simpa [markers] using this
  change ((ids M z).map (mark M z))[(markers M z).idxOf (mark M z i)]? = _ at h
  rw [List.getElem?_map] at h
  have he (k : ℕ) (hk : k < Tape.size M z) : (ids M z)[k]? = some (k+1) := by
    simp [ids,window,hk,Nat.add_comm]
  rw [he _ hx,Option.map_some] at h
  exact mark_inj M z (Nat.succ_le_of_lt hx) ((id_iff M z _).mp hi).2 (Option.some.inj h)

theorem child_size {i : ℕ} (hi : i ∈ ids M z) : extent M z (mark M z i) = n M z i := by
  rw [extent,ite_eq_right (mark_bound M z hi).1.ne',child_mark M z hi]

def shape : Shape where
  children := markers M z
  size := extent M z
  odd a ha := by
    obtain ⟨i,_,rfl⟩ := (marker_iff M z _).mp ha
    unfold mark; omega
  bound a ha := by
    obtain ⟨i,hi,rfl⟩ := (marker_iff M z _).mp ha
    change mark M z i < R M z
    exact Nat.lt_of_succ_lt (mark_bound M z hi).2
  long a _ := by
    have := long M z
    unfold extent n; split <;> omega
  even a _ := by unfold extent R n; split <;> omega
  nodup := markers_nd M z

theorem slots_eq : (shape M z).slots.length + 1 = r M z := by
  have he : ((markers M z).map (extent M z)) = (ids M z).map (n M z) := by
    change ((ids M z).map (mark M z)).map _ = _
    rw [List.map_map]
    exact List.map_congr_left fun i hi => child_size M z hi
  simp only [Shape.slots,shape,List.length_flatMap,List.length_map,List.length_range,List.map_cons,
    List.sum_cons,he,r,show extent M z 0 = R M z by rfl]
  omega

theorem size_formula :
    r M z = 2 * L M z + 3 + 34 * Tape.size M z + 8 * ((reads M z).length - Tape.size M z) ∧
    f M z + 4 * Tape.size M z = r M z + 1 := by
  rw [f,r,R,rings_size]; omega

theorem size_bounds :
    108 * Tape.size M z ≤ f M z + 1 ∧
    2 * (r M z + f M z + 1) ≤ 1040 * Tape.size M z ∧
    3 * r M z + 4 * f M z + 1 ≤ 1820 * Tape.size M z ∧ (f M z) % 2 = 0 := by
  have hw : 5 * width z.val + 6 ≤ Tape.size M z := by
    unfold Tape.size T Tape.stop spanR leftSize rightSize; omega
  obtain ⟨hr,hf⟩ := size_formula M z
  obtain ⟨ha,hb⟩ := read_bounds M z
  rw [commands_eq] at hr
  omega

theorem slots_cost : ComputableInPolyTime (slots M) encKnown Double.encTour := by
  have h := ComputableInPolyTime.id' (encIn := encSel)
  have he : ComputableInPolyTime Steps.inputs encSel encLits := by
    have h1 := h.fst'
    have h2 := h.snd'.fst'
    have h3 := h.snd'.snd'.fst'
    have h4 := h.snd'.snd'.snd'
    unfold Steps.inputs
    fun_prop
  exact (ComputableInPolyTime.map (.fst _ _)).comp
    (flatMapWithInput (blocks_poly M) (he.comp (.snd _ _)))

theorem reads_cost : ComputableInPolyTime (reads M) encKnown Double.encTour := by
  apply filterWithInput (slots_cost M)
  have hi := ComputableInPolyTime.snd encKnown encNat
  fun_prop

theorem occurrences_cost : ComputableInPolyTime (fun q : Known × ℕ => occurrences M q.1 q.2)
    (encProd encKnown encNat) encUnary := by
  simp only [occurrences,List.count_eq_length_filter]
  apply (length_list encNat).comp
  apply filterWithInput ((reads_cost M).comp (.fst _ _))
  have hx := (ComputableInPolyTime.snd encKnown encNat).comp
    (ComputableInPolyTime.fst (encProd encKnown encNat) encNat)
  have hi := ComputableInPolyTime.snd (encProd encKnown encNat) encNat
  exact hi.decide_eq' hx

theorem child_cost : _root_.SmithOdd.Tape.Names encKnown (child M) :=
  (unary_to_binary.comp (idxOfWithInput ((markers_poly M).comp (.fst _ _)) (.snd _ _))).binary_add'
    (.const 1)

private theorem twice_length {g : Known → Pairing.Wiring}
    (hg : ComputableInPolyTime g encKnown encEdgeList) :
    ComputableInPolyTime (fun a => 2 * (g a).length + 2) encKnown encUnary := by
  have hm := (length_list encPair).comp hg
  exact ((ComputableInPolyTime.const 2).unary_mul' hm).unary_add' (.const 2)

theorem R_cost : ComputableInPolyTime (R M) encKnown encUnary :=
  twice_length (Slots.commands_poly M)

theorem shape_cost : Shape.Poly encKnown (shape M) where
  children := markers_poly M
  size := by
    have hz := ComputableInPolyTime.fst encKnown encNat
    have hc := (occurrences_cost M).comp (hz.prod (child_cost M))
    exact ite_decide ((ComputableInPolyTime.snd _ _).decide_eq' (.const 0)) ((R_cost M).comp hz)
      ((ComputableInPolyTime.const 34).unary_add'
        ((ComputableInPolyTime.const 8).unary_mul' (hc.unary_sub' (.const 1))))

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.shape_cost
#print axioms SmithOdd.Short.Geometry.size_bounds
