module
public import SmithOdd.HubWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! The complete state trace of a matching word is polynomial-time, even
for malformed input. A step adds at most two wires and never introduces
a label beyond the initial contacts, the instructions and the pivot. -/
@[expose] public section

namespace SmithOdd.Pairing

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Network

theorem step_growth (W : Wiring) (c : Wire) :
    (step W c).length ≤ W.length + 2 ∧ ends (step W c) ⊆ 0 :: c.1 :: c.2 :: ends W := by
  constructor
  · simp only [step,List.length_cons]
    exact Nat.add_le_add_right ((List.length_filter_le _ _).trans (List.length_filter_le _ _)) 2
  · intro x hx
    change x ∈ 0 :: c.1 :: partner 0 W :: c.2 :: ends (removeAt c.1 (removeAt 0 W)) at hx
    simp only [List.mem_cons] at hx ⊢
    rcases hx with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · subst x
      by_cases hh : 0 ∈ ends W
      · exact .inr (.inr (.inr (endpoints (partner_mem hh)).2))
      · exact .inl (absent hh).2
    · exact .inr (.inr (.inl h))
    · obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h
      exact .inr (.inr (.inr (List.mem_flatMap.mpr
        ⟨e,(List.mem_filter.mp (List.mem_filter.mp he).1).1,hm⟩)))

/-- All labels are bounded by the combined initial encoding. -/
theorem run_bound (W cmds : Wiring) :
    (cmds.foldl step W).length ≤ W.length + 2*cmds.length ∧
    ends (cmds.foldl step W) ⊆ 0 :: (ends W ++ ends cmds) := by
  induction cmds generalizing W with
  | nil => simp
  | cons c cmds ih =>
    obtain ⟨hl,hs⟩ := ih (step W c)
    obtain ⟨hl',hs'⟩ := step_growth W c
    constructor
    · rw [List.foldl_cons,List.length_cons]; omega
    · intro x hx
      have h := hs hx
      change x ∈ 0 :: (ends W ++ (c.1 :: c.2 :: ends cmds))
      simp only [List.mem_cons,List.mem_append] at h ⊢
      rcases h with h|h|h
      · exact .inl h
      · have := hs' h
        simp only [List.mem_cons] at this
        tauto
      · exact .inr (.inr (.inr (.inr h)))

variable {α : Type} {enc : α ↪ List Bool} {W cmds : α → Wiring}

theorem run_poly (hw : ComputableInPolyTime W enc encEdgeList)
    (hc : ComputableInPolyTime cmds enc encEdgeList) :
    ComputableInPolyTime (fun x => (cmds x).foldl step (W x)) enc encEdgeList := by
  let cap := fun x => (encEdgeList (W x)).length + (encEdgeList (cmds x)).length
  have hb : PolyBounded (fun x => (enc x).length) cap :=
    hw.polyBounded_length.add hc.polyBounded_length
  refine (foldl_spec (step := step) hc hw step_poly
    (fun x l s => s = l.foldl step (W x)) (fun _ => rfl) ?_
    ((hb.add hb).mul (((PolyBounded.const 2).mul
       ((((PolyBounded.const 2).mul hb).add (.const 1)).add hb)).add (.const 1))) ?_).1
  · rintro x l s c _ rfl
    simp [List.foldl_append]
  · rintro x l s hl rfl
    obtain ⟨hs,he⟩ := run_bound (W x) l
    have hh : (l.foldl step (W x)).length ≤ cap x + cap x := by
      have h1 : (W x).length ≤ (encEdgeList (W x)).length := length_le_length_encList _ _
      have h2 : (cmds x).length ≤ (encEdgeList (cmds x)).length := length_le_length_encList _ _
      have h3 := hl.length_le
      unfold cap
      omega
    have hv (i : ℕ) (hi : i ∈ ends (l.foldl step (W x))) : (encNat i).length ≤ cap x := by
      have hh := he hi
      simp only [List.mem_cons,List.mem_append] at hh
      rcases hh with rfl|h|h
      · exact Nat.zero_le _
      · exact (wire_length _ _ h).trans (Nat.le_add_right _ _)
      · obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h
        exact (wire_length (cmds x) i (List.mem_flatMap.mpr ⟨e,hl.subset he,hm⟩)).trans
          (Nat.le_add_left _ _)
    apply length_encList_le_mul Hub.encPair hh
    rintro ⟨i,j⟩ hw
    have h1 := hv i (List.mem_flatMap.mpr ⟨_,hw,by simp⟩)
    have h2 := hv j (List.mem_flatMap.mpr ⟨_,hw,by simp⟩)
    simp only [Hub.encPair,length_encProd]
    omega

theorem stateAt_poly {i : α → ℕ} (hw : ComputableInPolyTime W enc encEdgeList)
    (hc : ComputableInPolyTime cmds enc encEdgeList) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => stateAt (W x) (cmds x) (i x)) enc encEdgeList :=
  run_poly hw (cmds := fun x => (cmds x).take (i x)) (by fun_prop)

theorem history_eq (W cmds : Wiring) :
    history W cmds = (List.range (cmds.length+1)).map (stateAt W cmds) := by
  induction cmds generalizing W with
  | nil => simp [history,stateAt]
  | cons c cmds ih =>
    rw [history,ih,List.length_cons,@List.range_succ_eq_map (cmds.length+1),List.map_cons,List.map_map]
    rfl

theorem history_poly (hw : ComputableInPolyTime W enc encEdgeList)
    (hc : ComputableInPolyTime cmds enc encEdgeList) :
    ComputableInPolyTime (fun x => history (W x) (cmds x)) enc (encList encEdgeList) := by
  simp only [history_eq]
  have hl := ((length_list Hub.encPair).comp hc).unary_add' (.const 1)
  exact mapWithInput (ComputableInPolyTime.range.comp hl)
    (stateAt_poly (hw.comp (.fst _ _)) (hc.comp (.fst _ _)) (.snd _ _))

/-- Undo the step at this exact matching. -/
def undo (W : Wiring) (c : Wire) : Wire := (partner 0 W,c.2)

def inverse (W : Wiring) : Wiring → Wiring
  | [] => []
  | c::cs => inverse (step W c) cs ++ [undo W c]

theorem inverse_eq (W cmds : Wiring) :
    inverse W cmds = ((history W cmds).zip cmds).reverse.map (fun z => undo z.1 z.2) := by
  induction cmds generalizing W with
  | nil => simp [inverse]
  | cons c cs ih => simp [history,inverse,ih]

theorem inverse_poly (hw : ComputableInPolyTime W enc encEdgeList)
    (hc : ComputableInPolyTime cmds enc encEdgeList) :
    ComputableInPolyTime (fun x => inverse (W x) (cmds x)) enc encEdgeList := by
  simp only [inverse_eq]
  have hz := (ComputableInPolyTime.zip encEdgeList Hub.encPair).comp ((history_poly hw hc).prod hc)
  have hu : ComputableInPolyTime (fun z : Wiring × Wire => undo z.1 z.2)
      (encProd encEdgeList Hub.encPair) Hub.encPair :=
    (partner_poly (.const 0) (.fst _ _)).prod (ComputableInPolyTime.snd _ _).snd'
  apply (ComputableInPolyTime.map hu).comp (g := fun x => ((history (W x) (cmds x)).zip (cmds x)).reverse)
  fun_prop

end SmithOdd.Pairing
