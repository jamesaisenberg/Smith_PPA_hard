module
public import SmithOdd.HubSections

/-! Relabel a pivot program, or run it with extra disjoint wires. -/
@[expose] public section
namespace SmithOdd.Pairing
open Network Tape
variable {W U V cmds : Wiring} {a : ℕ → ℕ} {i : ℕ}

theorem rename_partner (ha : Function.Injective a) (i : ℕ) (W : Wiring) :
    partner (a i) (rename a W) = a (partner i W) := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    rw [show rename a ((x,y)::W) = (a x,a y)::rename a W from rfl]
    simp only [partner,beq_iff_eq,ha.eq_iff,ih]
    split_ifs <;> rfl

theorem rename_remove (ha : Function.Injective a) (i : ℕ) (W : Wiring) :
    removeAt (a i) (rename a W) = rename a (removeAt i W) := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    simp only [removeAt,rename,List.map_cons,List.filter_cons, Bool.and_eq_true,
      bne_iff_ne,ne_eq,ha.eq_iff] at ih ⊢
    split_ifs <;> simp only [List.map_cons,ih]

theorem rename_step (ha : Function.Injective a) (hz : a 0 = 0) (x y : ℕ) (W : Wiring) :
    step (rename a W) (a x,a y) = rename a (step W (x,y)) := by
  have hp := rename_partner ha 0 W
  have hr := rename_remove ha 0 W
  rw [hz] at hp hr
  simp only [step,hp,hr,rename_remove ha]
  simp [rename,hz]

theorem rename_legal (ha : Function.Injective a) (hz : a 0 = 0) (x y : ℕ) (W : Wiring) :
    legal (rename a W) (a x,a y) = legal W (x,y) := by
  have h (i : ℕ) : a i = 0 ↔ i = 0 := by exact (show a i = 0 ↔ a i = a 0 by rw [hz]).trans ha.eq_iff
  apply Bool.eq_iff_iff.mpr
  simp [legal,rename_partner ha,h,ha.eq_iff]

theorem rename_legalWord (ha : Function.Injective a) (hz : a 0 = 0) (W cmds : Wiring) :
    legalWord (rename a W) (rename a cmds) = legalWord W cmds := by
  induction cmds generalizing W with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨x,y⟩ := e
    rw [show rename a ((x,y)::L) = (a x,a y)::rename a L from rfl]
    rw [legalWord,legalWord,rename_legal ha hz,rename_step ha hz,ih]

theorem rename_fold (ha : Function.Injective a) (hz : a 0 = 0) (W cmds : Wiring) :
    (rename a cmds).foldl step (rename a W) = rename a (cmds.foldl step W) := by
  induction cmds generalizing W with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨x,y⟩ := e
    rw [show rename a ((x,y)::L) = (a x,a y)::rename a L from rfl]
    rw [List.foldl_cons,rename_step ha hz,ih,List.foldl_cons]

theorem rename_state (ha : Function.Injective a) (hz : a 0 = 0) (W cmds : Wiring) (i : ℕ) :
    stateAt (rename a W) (rename a cmds) i = rename a (stateAt W cmds i) := by
  have he : (rename a cmds).take i = rename a (cmds.take i) := by simp [rename]
  rw [stateAt,he,rename_fold ha hz]; rfl

theorem SameMates.rename_eq (h : SameMates U V) (ha : Function.Injective a) :
    SameMates (rename a U) (rename a V) := by
  intro i
  by_cases hn : ∃ j, a j = i
  · obtain ⟨j,rfl⟩ := hn
    rw [rename_partner ha,rename_partner ha,h j]
  · have hx (W : Wiring) : i ∉ ends (rename a W) := by
      rw [rename_ends]; rintro he; obtain ⟨j,_,hj⟩ := List.mem_map.mp he; exact hn ⟨_,hj⟩
    rw [(absent (hx U)).2,(absent (hx V)).2]

theorem Sparse.rename_of (h : Sparse U) (ha : Function.Injective a) (hz : a 0 = 0) :
    Sparse (rename a U) := by
  constructor <;> rw [rename_ends]
  · exact h.nodup.map ha
  · exact List.mem_map.mpr ⟨0,h.zero,hz⟩


theorem partner_left (hi : i ∈ ends U) (V : Wiring) : partner i (U ++ V) = partner i U := by
  induction U with
  | nil => simp [ends] at hi
  | cons e U ih =>
    obtain ⟨x,y⟩ := e
    change i ∈ x :: y :: ends U at hi
    simp only [List.mem_cons] at hi
    simp only [List.cons_append,partner,beq_iff_eq]
    split_ifs <;> first | rfl | exact ih (by tauto)

theorem partner_right (hi : i ∉ ends U) (V : Wiring) : partner i (U ++ V) = partner i V := by
  induction U with
  | nil => rfl
  | cons e U ih =>
    obtain ⟨x,y⟩ := e
    change i ∉ x :: y :: ends U at hi
    simp only [List.mem_cons,not_or] at hi
    simp [partner,hi,ih hi.2.2]

theorem SameMates.extra (h : SameMates U V) (hu : Sparse U) (hv : Sparse V) (W : Wiring) :
    SameMates (U ++ W) (V ++ W) := by
  intro i
  by_cases hi : i ∈ ends U
  · rw [partner_left hi,partner_left ((h.ends_perm hu hv).mem_iff.mp hi),h i]
  · rw [partner_right hi,partner_right (mt (h.ends_perm hu hv).mem_iff.mpr hi)]

theorem SameMates.perm (h : U.Perm V) (hu : (ends U).Nodup) : SameMates U V := by
  have hp : (ends U).Perm (ends V) := h.flatMap_right _
  intro i
  by_cases hi : i ∈ ends U
  · exact (partner_of_mem (hp.nodup_iff.mp hu)
      ((or_congr h.mem_iff h.mem_iff).mp (partner_mem hi))).symm
  · rw [(absent hi).2,(absent (mt hp.mem_iff.mpr hi)).2]

theorem frame_run (hu : Sparse U) (hl : legalWord U cmds = true)
    (hd : List.Disjoint (ends U) (ends V)) :
    legalWord (U ++ V) cmds = true ∧
    cmds.foldl step (U ++ V) = cmds.foldl step U ++ V := by
  induction cmds generalizing U with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [legalWord,Bool.and_eq_true] at hl
    have ha := (legal_mem hl.1).1
    have he : step (U ++ V) c = step U c ++ V := by
      have hr (i : ℕ) (A : Wiring) (hi : i ∈ ends U) :
          removeAt i (A ++ V) = removeAt i A ++ V := by
        rw [show removeAt i (A ++ V) = removeAt i A ++ removeAt i V by
          simp only [removeAt,List.filter_append],(absent (hd hi)).1]
      simp only [step,partner_left hu.zero,hr _ _ hu.zero,hr _ _ ha,List.cons_append]
    have hg : legal (U ++ V) c = true := by
      unfold legal; rw [partner_left ha]; exact hl.1
    have ht := ih (hu.next hl.1) hl.2 (fun _ hh => hd ((hu.step_perm hl.1).mem_iff.mp hh))
    simp only [legalWord,hg,List.foldl_cons,he,ht.1,ht.2,Bool.and_self,and_self]

theorem legal_take (hl : legalWord U cmds = true) (k : ℕ) :
    legalWord U (cmds.take k) = true := by
  have hl' := hl
  rw [← List.take_append_drop k cmds,legal_append,Bool.and_eq_true] at hl'
  exact hl'.1

theorem frame_state (hu : Sparse U) (hl : legalWord U cmds = true)
    (hd : List.Disjoint (ends U) (ends V)) (k : ℕ) :
    stateAt (U ++ V) cmds k = stateAt U cmds k ++ V :=
  (frame_run hu (legal_take hl k) hd).2

theorem SameMates.color_iff (h : SameMates U V) (hu : Sparse U) (hv : Sparse V) (f : Color ℕ) :
    Respects U f ↔ Respects V f := by
  constructor
  · rintro hh ⟨i,j⟩ he
    exact (follow_color hh i).trans (congrArg f ((h i).trans (partner_of_mem hv.nodup (.inl he))))
  · rintro hh ⟨i,j⟩ he
    exact (follow_color hh i).trans (congrArg f ((h i).symm.trans (partner_of_mem hu.nodup (.inl he))))

end SmithOdd.Pairing
