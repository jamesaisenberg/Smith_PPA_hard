module
public import SmithOdd.HubEmit
public import SmithOdd.FiniteWord
public import SmithOdd.SplicePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! The wire list actually laid down by a legal matching word.
Its first pair is the parent link, which belongs to the core of the board.
Only the remaining pairs are submitted for wiring compression. -/

@[expose] public section

namespace SmithOdd.Pairing
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Network Tape

def ringSize (cmds : Wiring) := 2*cmds.length+6

def emitted (W : Wiring) (first : Wire) (cmds : Wiring) (loc b : ℕ → ℕ) :=
  Tape.emit 0 (partner 0 W) (target cmds) (stateAt (step W first) cmds) loc cmds.length b

def ringBody (W : Wiring) (first : Wire) (cmds : Wiring) (loc b : ℕ → ℕ) :=
  (emitted W first cmds loc b).drop 1

variable {n : ℕ} {W cmds : Wiring} {first last : Wire}

theorem emit_parts (W : Wiring) (first : Wire) (cmds : Wiring) (loc b : ℕ → ℕ) :
    emitted W first cmds loc b = (loc 0, b 0) :: ringBody W first cmds loc b := by
  simp only [ringBody,emitted,emit,List.drop_succ_cons,List.drop_zero]

theorem body_colors (W : Wiring) (first : Wire) (cmds : Wiring) (loc b : ℕ → ℕ)
    (f : Color ℕ) :
    f (loc 0) = f (b 0) ∧ Respects (ringBody W first cmds loc b) f ↔
    Closed 0 (partner 0 W) (target cmds) (stateAt (step W first) cmds) cmds.length
      (f ∘ b) (f ∘ loc) := by
  rw [← respects_cons,← emit_parts,emitted,emit_iff]

theorem middle_matches (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true) :
    ∀ i, Matches n (stateAt (step W first) cmds i) := by
  obtain ⟨a,b⟩ := first
  rw [legalWord,legal_append,Bool.and_eq_true,Bool.and_eq_true] at hl
  exact (trace_spec (legal_step hw hl.1).1 hl.2.1).1

theorem emit_contacts (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true) (hx : last.1 = partner 0 W)
    (loc b : ℕ → ℕ) :
    (ends (emitted W first cmds loc b)).Perm
      ((List.range n).map b ++ (List.range (ringSize cmds)).map loc) := by
  have h := program hw hl hx
  have hm := middle_matches hw hl
  have hs := target_bound hw h.first
  apply emit_ends loc List.nodup_range (List.mem_range.mpr (Nat.zero_lt_of_lt hs))
    (List.mem_range.mpr hs) h.first.ne _ (hm 0)
  exact fun i hi =>
    ⟨List.mem_range.mpr (target_bound (hm _) (h.middle i hi)),(h.middle i hi).ne⟩

theorem body_contacts (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true) (hx : last.1 = partner 0 W)
    (loc b : ℕ → ℕ) :
    (ends (ringBody W first cmds loc b)).Perm
      ((List.range n).tail.map b ++ (List.range (ringSize cmds)).tail.map loc) := by
  have hp := emit_contacts hw hl hx loc b
  have hn := target_bound hw (program hw hl hx).first
  have nn : 0 < n := by omega
  have he (m : ℕ) (hm : 0 < m) : List.range m = 0 :: (List.range m).tail := by
    rw [List.range_eq_range',show m = (m-1)+1 by omega,List.range'_succ]
    simp
  rw [emit_parts,he _ nn,he (ringSize cmds) (by unfold ringSize; omega),List.map_cons,
    List.map_cons,List.cons_append] at hp
  change (loc 0 :: b 0 :: ends (ringBody W first cmds loc b)).Perm _ at hp
  have hp' := (List.Perm.swap _ _ _).trans hp
  apply List.Perm.cons_inv (a := loc 0)
  apply List.Perm.cons_inv (a := b 0)
  exact hp'.trans (.cons _ List.perm_middle)

section
variable {α : Type} {enc : α ↪ List Bool}

theorem target_poly {cmds : α → Wiring} (hc : ComputableInPolyTime cmds enc encEdgeList) :
    Names enc (fun x => target (cmds x)) := by
  have hp := hc.comp (ComputableInPolyTime.fst enc encNat)
  have hi := (length_list Hub.encPair).comp hp
  have ht := hi.binary_min_unary' (ComputableInPolyTime.snd enc encNat)
  have he (W : Wiring) (k : ℕ) :
      target W k = (W.getD (min W.length k) (0,0)).1 := by
    rw [List.getD_eq_getElem?_getD,target]
    by_cases h : k < W.length
    · rw [min_eq_right h.le]
    · simp [min_eq_left (Nat.le_of_not_lt h),List.getElem?_eq_none (Nat.le_of_not_lt h)]
  unfold Names
  simp_rw [he]
  exact (listGetDWithInput hp ht (0,0)).fst'

theorem step_poly : ComputableInPolyTime (fun x : Wiring × Wire => step x.1 x.2)
    (encProd encEdgeList Hub.encPair) encEdgeList := by
  unfold step
  fun_prop

theorem emitted_poly {W cmds : α → Wiring} {first : α → Wire} {loc b : α → ℕ → ℕ}
    (hw : ComputableInPolyTime W enc encEdgeList)
    (hf : ComputableInPolyTime first enc Hub.encPair)
    (hc : ComputableInPolyTime cmds enc encEdgeList) (hl : Names enc loc) (hb : Names enc b) :
    ComputableInPolyTime (fun x => emitted (W x) (first x) (cmds x) (loc x) (b x))
      enc encEdgeList :=
  emit_poly (M := fun x => stateAt (step (W x) (first x)) (cmds x)) (.const 0)
    (partner_poly (.const 0) hw) (target_poly hc) (by
      simp only [stateAt,List.take_zero,List.foldl_nil]
      exact step_poly.comp (hw.prod hf)) hl ((length_list Hub.encPair).comp hc) hb

theorem body_poly {W cmds : α → Wiring} {first : α → Wire} {loc b : α → ℕ → ℕ}
    (hw : ComputableInPolyTime W enc encEdgeList)
    (hf : ComputableInPolyTime first enc Hub.encPair)
    (hc : ComputableInPolyTime cmds enc encEdgeList) (hl : Names enc loc) (hb : Names enc b) :
    ComputableInPolyTime (fun x => ringBody (W x) (first x) (cmds x) (loc x) (b x))
      enc encEdgeList := by
  have he := emitted_poly hw hf hc hl hb
  unfold ringBody
  fun_prop

end
end SmithOdd.Pairing
