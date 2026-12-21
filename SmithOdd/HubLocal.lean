module
public import SmithOdd.HubVisit

/-! A matching on a subset of labels, and its simulation inside a
larger matching. The local program can be checked in isolation. -/
@[expose] public section

namespace SmithOdd.Pairing

open Network

variable {n i a b : ℕ} {W U cmds : Wiring} {c : Wire}

/-- A matching with a pivot at 0. The other labels need not be contiguous. -/
structure Sparse (U : Wiring) : Prop where
  nodup : (ends U).Nodup
  zero : 0 ∈ ends U

theorem Sparse.ne (hu : Sparse U) (hi : i ∈ ends U) : partner i U ≠ i := by
  have hd := (extract hu.nodup hi).1.nodup_iff.mp hu.nodup
  exact fun h => (List.nodup_cons.mp hd).1 (List.mem_cons.mpr (.inl h.symm))

theorem legal_mem (hc : legal U c = true) : c.1 ∈ ends U ∧ c.2 ∈ ends U := by
  simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hc
  have hi : c.1 ∈ ends U := by_contra fun h => hc.1.2 ((absent h).2.symm.trans hc.2)
  exact ⟨hi,hc.2 ▸ (endpoints (partner_mem hi)).2⟩

theorem Sparse.peel (hu : Sparse U) (hl : legal U (a,b) = true) :
    (ends U).Perm (0 :: partner 0 U :: a :: b :: ends (removeAt a (removeAt 0 U))) := by
  have hm : a ∈ ends U := (legal_mem hl).1
  simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hl
  obtain ⟨⟨⟨ha,hb⟩,_⟩,hab⟩ := hl
  have he := partner_mem hm
  rw [hab] at he
  have hr : (a,b) ∈ removeAt 0 U ∨ (b,a) ∈ removeAt 0 U := by
    simp [removeAt,ha.symm,hb.symm,he]
  have h := (extract hu.nodup hu.zero).1
  have hd := (List.nodup_cons.mp (List.nodup_cons.mp (h.nodup_iff.mp hu.nodup)).2).2
  have h' := (extract hd (endpoints hr).1).1
  rw [partner_of_mem hd hr] at h'
  exact h.trans (.cons _ (.cons _ h'))

theorem Sparse.step_perm (hu : Sparse U) (hl : legal U c = true) :
    (ends (step U c)).Perm (ends U) := by
  obtain ⟨a,b⟩ := c
  exact (List.Perm.cons 0 (List.Perm.swap _ _ _)).trans (hu.peel hl).symm

theorem Sparse.next (hu : Sparse U) (hl : legal U c = true) : Sparse (step U c) :=
  ⟨(hu.step_perm hl).nodup_iff.mpr hu.nodup,List.mem_cons_self⟩

theorem Sparse.mate (hu : Sparse U) (hl : legal U (a,b) = true) (i : ℕ) :
    partner i (step U (a,b)) =
    if i = 0 then a else if i = a then 0 else
    if i = partner 0 U then b else if i = b then partner 0 U else partner i U := by
  have he := hu.peel hl
  simp only [step,partner,beq_iff_eq]
  split_ifs <;> try rfl
  by_cases hi : i ∈ ends U
  · have h1 := he.mem_iff.mp hi
    simp only [List.mem_cons] at h1
    have h2 : i ∈ ends (removeAt a (removeAt 0 U)) := by tauto
    have hd := (List.nodup_cons.mp (List.nodup_cons.mp
      ((extract hu.nodup hu.zero).1.nodup_iff.mp hu.nodup)).2).2
    have h3 : i ∈ ends (removeAt 0 U) := by
      obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h2
      exact List.mem_flatMap.mpr ⟨e,(List.mem_filter.mp he).1,hm⟩
    exact ((remove_partner hu.nodup h3).trans (remove_partner hd h2)).symm
  · have h2 : i ∉ ends (removeAt a (removeAt 0 U)) :=
      fun hh => hi (he.mem_iff.mpr (by simp [hh]))
    rw [(absent h2).2,(absent hi).2]

theorem Sparse.run (hu : Sparse U) (hl : legalWord U cmds = true) :
    Sparse (cmds.foldl step U) ∧ (ends (cmds.foldl step U)).Perm (ends U) ∧
    ends cmds ⊆ ends U := by
  induction cmds generalizing U with
  | nil => exact ⟨hu,.refl _,List.nil_subset _⟩
  | cons c cs ih =>
    rw [legalWord,Bool.and_eq_true] at hl
    obtain ⟨h1,h2,h3⟩ := ih (hu.next hl.1) hl.2
    exact ⟨h1,h2.trans (hu.step_perm hl.1),List.cons_subset.mpr ⟨(legal_mem hl.1).1,
      List.cons_subset.mpr ⟨(legal_mem hl.1).2,fun _ h => (hu.step_perm hl.1).mem_iff.mp (h3 h)⟩⟩⟩

/-- Every local wire occurs in the global matching, possibly reversed. -/
def Tracks (W U : Wiring) := ∀ i ∈ ends U, partner i W = partner i U

theorem Tracks.run (h : Tracks W U) (hw : Matches n W) (hu : Sparse U)
    (hl : legalWord U cmds = true) :
    legalWord W cmds = true ∧ Tracks (cmds.foldl step W) (cmds.foldl step U) ∧
      inverse W cmds = inverse U cmds := by
  induction cmds generalizing W U with
  | nil => exact ⟨rfl,h,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    rw [legalWord,Bool.and_eq_true] at hl
    have hg : legal W (a,b) = true := by
      simp only [legal,h a (legal_mem hl.1).1]
      exact hl.1
    have hs : Tracks (step W (a,b)) (step U (a,b)) := by
      intro i hi
      rw [mate_after hw hg,hu.mate hl.1,h 0 hu.zero,h i ((hu.step_perm hl.1).mem_iff.mp hi)]
    obtain ⟨h1,h2,h3⟩ := ih hs (legal_step hw hg).1 (hu.next hl.1) hl.2
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨hg,h1⟩,h2,by simp only [inverse,h3,undo,h 0 hu.zero]⟩

theorem SameMates.sparse_step (h : SameMates W U) (hw : Sparse W) (hu : Sparse U)
    (hl : legal W c = true) : SameMates (step W c) (step U c) := by
  obtain ⟨a,b⟩ := c
  have hl' := (h.legal_eq (a,b)).symm.trans hl
  intro i
  rw [hw.mate hl,hu.mate hl',h 0,h i]

theorem Sparse.undo_step (hu : Sparse U) (hl : legal U c = true) :
    legal (step U c) (undo U c) = true ∧
      SameMates (step (step U c) (undo U c)) U := by
  obtain ⟨a,b⟩ := c
  have hd := (hu.peel hl).nodup_iff.mp hu.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at hd
  have h0 : partner 0 (step U (a,b)) = a := by rw [hu.mate hl]; simp
  have hl' : legal (step U (a,b)) (partner 0 U,b) = true := by
    simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,hu.mate hl]
    grind
  refine ⟨hl',?_⟩
  have hab : partner a U = b := by simpa [legal] using
    (show partner a U == b from (Bool.and_eq_true _ _).mp hl |>.2)
  have hb : partner b U = a := by rw [← hab,partner_inv hu.nodup (legal_mem hl).1]
  have hx0 := partner_inv hu.nodup hu.zero
  intro i
  change partner i (step (step U (a,b)) (partner 0 U,b)) = _
  rw [(hu.next hl).mate hl',h0,hu.mate hl]
  grind

theorem Sparse.back (hu : Sparse U) (hl : legalWord U cmds = true) :
    legalWord (cmds.foldl step U) (inverse U cmds) = true ∧
      SameMates ((inverse U cmds).foldl step (cmds.foldl step U)) U := by
  induction cmds generalizing U with
  | nil => exact ⟨rfl,SameMates.refl _⟩
  | cons c cs ih =>
    rw [legalWord,Bool.and_eq_true] at hl
    have h1 := hu.next hl.1
    obtain ⟨h2,h3⟩ := ih h1 hl.2
    have h4 := ((h1.run hl.2).1.run h2).1
    obtain ⟨hu,hv⟩ := hu.undo_step hl.1
    have h5 := (h3.symm.legal_eq _).symm.trans hu
    rw [List.foldl_cons,inverse,legal_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨by simp [h2,legalWord,h5],(h3.sparse_step h4 h1 h5).trans hv⟩

theorem SameMates.sparse_run (h : SameMates W U) (hw : Sparse W) (hu : Sparse U)
    (hl : legalWord W cmds = true) :
    legalWord U cmds = true ∧ SameMates (cmds.foldl step W) (cmds.foldl step U) ∧
      inverse W cmds = inverse U cmds := by
  induction cmds generalizing W U with
  | nil => exact ⟨rfl,h,rfl⟩
  | cons c cs ih =>
    rw [legalWord,Bool.and_eq_true] at hl
    have hh := (h.legal_eq c).symm.trans hl.1
    obtain ⟨h1,h2,h3⟩ := ih (h.sparse_step hw hu hl.1) (hw.next hl.1)
      (hu.next hh) hl.2
    rw [legalWord,Bool.and_eq_true]
    exact ⟨⟨hh,h1⟩,h2,by simp only [inverse,h3,undo,h 0]⟩

theorem inverse_append (W left right : Wiring) :
    inverse W (left ++ right) = inverse (left.foldl step W) right ++ inverse W left := by
  induction left generalizing W with
  | nil => simp [inverse]
  | cons c cs ih => simp [inverse,ih]

theorem Sparse.inverse_inverse (hu : Sparse U) (hl : legalWord U cmds = true) :
    inverse (cmds.foldl step U) (inverse U cmds) = cmds := by
  induction cmds generalizing U with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    rw [legalWord,Bool.and_eq_true] at hl
    have h1 := hu.next hl.1
    have h3 := (h1.back hl.2).2
    rw [List.foldl_cons,inverse,inverse_append,ih h1 hl.2]
    simp only [inverse,undo,h3 0,hu.mate hl.1,ite_true,List.nil_append,List.cons_append]

end SmithOdd.Pairing
