module
public import SmithOdd.HubTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Legal inverse words return to exactly the original matching,
allowing list order and edge orientation to vary. -/
@[expose] public section

namespace SmithOdd.Pairing
open Network Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {n a b : ℕ} {W U cmds : Wiring} {c : Wire}

def SameMates (W U : Wiring) := ∀ i, partner i W = partner i U

theorem SameMates.refl (W : Wiring) : SameMates W W := fun _ => rfl

theorem SameMates.trans {V : Wiring} (h : SameMates W U) (g : SameMates U V) :
    SameMates W V := fun i => (h i).trans (g i)

theorem SameMates.symm (h : SameMates W U) : SameMates U W := fun i => (h i).symm

theorem SameMates.respects (h : SameMates W U) (hw : Matches n W)
    (f : Color ℕ) (hu : Respects U f) : Respects W f := by
  rintro ⟨i,j⟩ he
  exact (follow_color hu i).trans
    (congrArg f ((h i).symm.trans (partner_of_mem hw.nodup (Or.inl he))))

theorem SameMates.legal_eq (h : SameMates W U) (c : Wire) : legal W c = legal U c := by
  unfold Pairing.legal
  rw [h c.1]

theorem mate_after (hw : Matches n W) (hl : legal W (a,b) = true) (i : ℕ) :
    partner i (step W (a,b)) =
    if i = 0 then a else if i = a then 0 else
    if i = partner 0 W then b else if i = b then partner 0 W else partner i W := by
  obtain ⟨he,_⟩ := step_aux hw hl
  simp only [step,partner,beq_iff_eq]
  split_ifs <;> try rfl
  by_cases hi : i ∈ ends W
  · have h1 := he.mem_iff.mp hi
    simp only [List.mem_cons] at h1
    have h2 : i ∈ ends (removeAt a (removeAt 0 W)) := by tauto
    have hd : (ends (removeAt 0 W)).Nodup := by
      have h0 : 0 ∈ ends W := he.mem_iff.mpr List.mem_cons_self
      exact (List.nodup_cons.mp (List.nodup_cons.mp ((extract hw.nodup h0).1.nodup_iff.mp hw.nodup)).2).2
    have h3 : i ∈ ends (removeAt 0 W) := by
      obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h2
      exact List.mem_flatMap.mpr ⟨e,(List.mem_filter.mp he).1,hm⟩
    exact ((remove_partner hw.nodup h3).trans (remove_partner hd h2)).symm
  · have h2 : i ∉ ends (removeAt a (removeAt 0 W)) :=
      fun hh => hi (he.mem_iff.mpr (by simp [hh]))
    rw [(absent h2).2,(absent hi).2]

theorem SameMates.step_eq (h : SameMates W U) (hw : Matches n W) (hu : Matches n U)
    (hl : legal W c = true) : SameMates (step W c) (step U c) := by
  obtain ⟨a,b⟩ := c
  have hl' := (h.legal_eq (a,b)).symm.trans hl
  intro i
  rw [mate_after hw hl,mate_after hu hl',h 0,h i]

theorem SameMates.run (h : SameMates W U) (hw : Matches n W) (hu : Matches n U)
    (hl : legalWord W cmds = true) :
    legalWord U cmds = true ∧ Matches n (cmds.foldl step U) ∧
      SameMates (cmds.foldl step W) (cmds.foldl step U) := by
  induction cmds generalizing W U with
  | nil => exact ⟨rfl,hu,h⟩
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    rw [legalWord,Bool.and_eq_true] at hl
    have hh := (h.legal_eq (a,b)).symm.trans hl.1
    obtain ⟨h1,h2,h3⟩ := ih (h.step_eq hw hu hl.1) (legal_step hw hl.1).1
      (legal_step hu hh).1 hl.2
    rw [legalWord,Bool.and_eq_true]
    exact ⟨⟨hh,h1⟩,h2,h3⟩

theorem run_matches (hw : Matches n W) (hl : legalWord W cmds = true) :
    Matches n (cmds.foldl step W) := ((SameMates.refl W).run hw hw hl).2.1

theorem undo_step (hw : Matches n W) (hl : legal W c = true) :
    legal (step W c) (undo W c) = true ∧
      SameMates (step (step W c) (undo W c)) W := by
  obtain ⟨a,b⟩ := c
  obtain ⟨he,_⟩ := step_aux hw hl
  have hd := he.nodup_iff.mp hw.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at hd
  have hx : partner 0 W ≠ 0 := Ne.symm hd.1.1
  have h0 : partner 0 (step W (a,b)) = a := by rw [mate_after hw hl]; simp
  have hu : legal (step W (a,b)) (partner 0 W,b) = true := by
    simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,mate_after hw hl]
    grind
  refine ⟨hu,?_⟩
  have hi : 0 ∈ ends W := he.mem_iff.mpr List.mem_cons_self
  have ha : a ∈ ends W := he.mem_iff.mpr (by simp)
  have hab : partner a W = b := by simpa [legal] using
    (show partner a W == b from (Bool.and_eq_true _ _).mp hl |>.2)
  have hb : partner b W = a := by rw [← hab,partner_inv hw.nodup ha]
  have hx0 := partner_inv hw.nodup hi
  intro i
  change partner i (step (step W (a,b)) (partner 0 W,b)) = _
  rw [mate_after (legal_step hw hl).1 hu,h0,mate_after hw hl]
  grind

theorem inverse_spec (hw : Matches n W) (hl : legalWord W cmds = true) :
    legalWord (cmds.foldl step W) (inverse W cmds) = true ∧
      SameMates ((inverse W cmds).foldl step (cmds.foldl step W)) W := by
  induction cmds generalizing W with
  | nil => exact ⟨rfl,SameMates.refl _⟩
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    rw [legalWord,Bool.and_eq_true] at hl
    have h1 := (legal_step hw hl.1).1
    obtain ⟨h2,h3⟩ := ih h1 hl.2
    have h4 := run_matches (run_matches h1 hl.2) h2
    obtain ⟨hu,hv⟩ := undo_step hw hl.1
    have h5 := (h3.symm.legal_eq _).symm.trans hu
    rw [List.foldl_cons,inverse,legal_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨by simp [h2,legalWord,h5],(h3.step_eq h4 h1 h5).trans hv⟩

theorem inverse_length (W cmds : Wiring) : (inverse W cmds).length = cmds.length := by
  induction cmds generalizing W with
  | nil => rfl
  | cons c cs ih => simp [inverse,ih]

theorem legalWord_eq (W cmds : Wiring) :
    legalWord W cmds = ((history W cmds).zip cmds).all (fun z => legal z.1 z.2) := by
  induction cmds generalizing W with
  | nil => simp [legalWord]
  | cons c cs ih => simp [legalWord,history,ih]

theorem legal_poly :
    ComputableInPolyTime (fun z : Wiring × Wire => legal z.1 z.2)
      (encProd encEdgeList Hub.encPair) encBool := by
  unfold legal
  simp only [bne_eq]
  fun_prop

theorem legalWord_poly {α : Type} {enc : α ↪ List Bool} {W cmds : α → Wiring}
    (hw : ComputableInPolyTime W enc encEdgeList) (hc : ComputableInPolyTime cmds enc encEdgeList) :
    ComputableInPolyTime (fun x => legalWord (W x) (cmds x)) enc encBool := by
  simp only [legalWord_eq]
  have hz := (ComputableInPolyTime.zip encEdgeList Hub.encPair).comp ((history_poly hw hc).prod hc)
  exact allWithEncoding (legal_poly.comp (ComputableInPolyTime.snd encBool _)) (.const false) hz

end SmithOdd.Pairing
