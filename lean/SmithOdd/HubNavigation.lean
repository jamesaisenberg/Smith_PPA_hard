module
public import SmithOdd.HubDetour

/-! Verify navigation at every prefix, including the two transient
states in which just one framing command has been applied. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function

variable {n a e i j x y : ℕ} {W U V Z cmds : Wiring} {s : Bank}
    {D : ℕ → Prop} {B : Address} {d : Bank}

theorem Region.outside (h : Region n a e U) (hx : 1 < x) (ho : x < a ∨ e < x) :
    x ∉ ends U := by rw [h.span]; omega

@[simp] theorem local_zero (x : ℕ) : localName 0 x = x := by
  unfold localName; split <;> simp_all

theorem Moved.first (hr : Region n a e U) (hw : Matches n W)
    (hp : partner 0 W = 1) (hs : Stores W a U) :
    Moved (n := n) W (step W (e,partner e W)) a e U false := by
  have hsep := hr.separate hw hp hs
  have hd := hsep.fresh hr.sparse
  have ha := hs.start hr.sparse
  have hc : legal W (e,partner e W) = true :=
    (Bool.and_eq_true _ _).mp (switch_three hw hp ha rfl hd).1 |>.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
  refine ⟨rfl,?_,?_,?_,(legal_step hw hc).1⟩
  · change Stores _ a _
    apply hs.unchanged
    · rw [mate_after hw hc,hp]
      grind
    · intro i hi hi0
      have hi1 : i ≠ 1 := fun heq => hsep.spacer (heq ▸ hi)
      have hie : i ≠ e := fun heq => hsep.right (heq ▸ hi)
      have hif : i ≠ partner e W := fun heq => hsep.beyond (heq ▸ hi)
      simp [mate_after hw hc,hp,hi0,hi1,hie,hif]
  · rw [mate_after hw hc,hp]
    grind
  · intro x hx ho hne
    have hh := (hr.occupy (x := a)).mp (.inl rfl)
    simp [mate_after hw hc,hp,hne,show x ≠ 0 by omega,show x ≠ 1 by omega,show x ≠ e by omega]

theorem Moved.enter (hr : Region n a e U) (hw : Matches n W)
    (hp : partner 0 W = 1) (hs : Stores W a U) :
    Moved (n := n) W (entry W a e) a e U true := by
  have hsep := hr.separate hw hp hs
  have hd := hsep.fresh hr.sparse
  have ha := hs.start hr.sparse
  obtain ⟨hv,ht,hkeep⟩ := hs.enter hw hr.sparse hp rfl hsep
  obtain ⟨_,_,h1,he,_⟩ := switch_three hw hp ha rfl hd
  have heq : entry W a e = step (step W (e,partner e W)) (partner 0 U,a) := by
    simp [entry,ha]
  rw [← heq] at h1 he
  refine ⟨mate_back hv (Ne.symm hr.distinct) he,?_,h1,?_,hv⟩
  · intro x hx
    simpa [Schedule.head] using ht x hx
  · intro x hx ho hne
    have hh := (hr.occupy (x := a)).mp (.inl rfl)
    apply hkeep _ _ (hr.outside hx ho)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega

theorem Moved.run (hm : Moved (n := n) W V a e U true)
    (hr : Region n a e U) (hsep : Separated a e (partner e W) U)
    (hl : legalWord U cmds = true) :
    Moved (n := n) W (cmds.foldl step V) a e (cmds.foldl step U) true := by
  have ht : Tracks V U := by
    intro x hx
    simpa [Schedule.head] using hm.head x hx
  obtain ⟨hg,hgt,_⟩ := ht.run hm.same hr.sparse hl
  have hsub := (hr.sparse.run hl).2.2
  have hd := hsep.ext
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
  have ha : partner a V = e := hm.turn
  refine ⟨run_away (x := a) hm.same hg (by grind) (by grind) ha (fun h => hr.left (hsub h)),?_,
    run_away hm.same hg (by decide) (by grind) hm.tail (fun h => hr.spacer (hsub h)),?_,
    run_matches hm.same hg⟩
  · intro x hx
    simpa [Schedule.head] using hgt x hx
  · intro x hx ho hne
    have hh := (hr.occupy (x := a)).mp (.inl rfl)
    have hnx := hr.outside hx ho
    have h0 : partner x V ≠ 0 := by
      intro he
      have hz := mate_back hm.same (show x ≠ 0 by omega) he
      rw [ht _ hr.sparse.zero] at hz
      exact hnx (hz ▸ (endpoints (partner_mem hr.sparse.zero)).2)
    exact (run_away hm.same hg (by omega) h0 rfl (fun h => hnx (hsub h))).trans
      (hm.keep _ hx ho hne)

theorem Moved.leave (hm : Moved (n := n) W V a e U true) (hr : Region n a e U)
    (hsep : Separated a e (partner e W) U) :
    Moved (n := n) W (step V (e,a)) a e U false := by
  have ht : Tracks V U := by
    intro x hx
    simpa [Schedule.head] using hm.head x hx
  have hd := hsep.fresh hr.sparse
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
  have ha : partner a V = e := hm.turn
  have he := mate_back hm.same hr.distinct ha
  have hc : legal V (e,a) = true := by simp [legal,he]; grind
  have hp : partner 0 V = partner 0 U := ht 0 hr.sparse.zero
  have hv := (legal_step hm.same hc).1
  refine ⟨rfl,?_,?_,?_,hv⟩
  · change Stores _ a _
    apply Stores.of_pairs hv hr.sparse (by grind)
    · rw [mate_after hm.same hc,hp]
      grind
    · intro x hx hx0 hp0
      have hxa : x ≠ a := fun heq => hr.left (heq ▸ hx)
      have hxe : x ≠ e := fun heq => hr.right (heq ▸ hx)
      have hxb : x ≠ partner 0 U := fun h => hp0 (by rw [h,partner_inv hr.sparse.nodup hr.sparse.zero])
      simp [mate_after hm.same hc,hp,hx0,hxa,hxe,hxb,ht x hx]
  · rw [mate_after hm.same hc,hp]
    have := hm.tail
    grind
  · intro x hx ho hne
    have hh := (hr.occupy (x := a)).mp (.inl rfl)
    have hnx := hr.outside hx ho
    have hxb : x ≠ partner 0 U := fun heq => hnx
      (heq.symm ▸ (endpoints (partner_mem hr.sparse.zero)).2)
    simp [mate_after hm.same hc,hp,hxb,show x ≠ 0 by omega,show x ≠ e by omega,
      show x ≠ a by omega,hm.keep _ hx ho hne]

theorem Line.visit (h : Line n D B d) (hw : Ready n D B s W)
    (hi : D i) (hl : legalWord (s i) cmds = true) (k : ℕ) :
    acceptsLine n D d (stateAt W (compile W (Schedule.visit (B i).1 (B i).2 cmds)) k) ↔
      Accepts D (judge B d) (update s i (stateAt (s i) cmds (k-2))) := by
  let a := (B i).1
  let e := (B i).2
  let f := partner e W
  let A : Wiring := [(e,f),(partner 0 (s i),a)]
  let C : Wiring := [(e,a),(1,f)]
  let word := compile W (Schedule.visit a e cmds)
  have hr := hw.region i hi
  have hs := hw.store i hi
  have hu := hr.sparse
  have hsep := hr.separate hw.cover hw.pivot hs
  have hx : word = A ++ cmds ++ C := (visit_local hs hw.cover hu hw.pivot rfl hsep hl).1
  have hv : A.foldl step W = entry W a e := by
    simp only [A,entry,a,e,f,List.foldl_cons,List.foldl_nil,hs.start hu]
  have hin := Moved.enter hr hw.cover hw.pivot hs
  have htr {K : Wiring} (hK : legalWord (s i) K = true) :
      Region n a e (K.foldl step (s i)) :=
    hr.move (hu.run hK).1 (hu.run hK).2.1.symm
  change acceptsLine _ _ _ (stateAt W word k) ↔ _
  by_cases hk : k = 0
  · subst k
    simpa [stateAt] using h.rest hw
  by_cases hk1 : k = 1
  · subst k
    have hm := Moved.first hr hw.cover hw.pivot hs
    have ha := h.detour_ok hi (h.detour_view hw hi hr hm) hm.turn
    rw [hx]
    simpa [stateAt,A,e,f] using ha
  have h2 : A.length ≤ k := by change 2 ≤ k; omega
  by_cases hk2 : k-2 ≤ cmds.length
  · rw [hx,List.append_assoc,at_right h2,hv,show A.length = 2 from rfl,at_left hk2]
    have hleg : legalWord (s i) (cmds.take (k-2)) = true := by
      conv at hl => arg 1; arg 2; rw [← List.take_append_drop (k-2) cmds]
      rw [legal_append,Bool.and_eq_true] at hl
      exact hl.1
    have hm := hin.run hr hsep hleg
    exact h.detour_ok hi (h.detour_view hw hi (htr hleg) hm) hm.turn
  have hfull : stateAt (s i) cmds (k-2) = cmds.foldl step (s i) := by
    rw [stateAt,List.take_of_length_le (by omega)]
  rw [hfull]
  by_cases hk3 : k = cmds.length+3
  · have hm := (hin.run hr hsep hl).leave (htr hl) (hsep.run hu hl)
    have hle : (A ++ cmds).length ≤ k := by simp [A]; omega
    have he : k - (A ++ cmds).length = 1 := by simp [A]; omega
    rw [hx,at_right hle,he,List.foldl_append,hv]
    exact h.detour_ok hi (h.detour_view hw hi (htr hl) hm) hm.turn
  have hfinish : word.length ≤ k := by simp [hx,A,C]; omega
  rw [stateAt,List.take_of_length_le hfinish]
  have hj : Local s (i,cmds) (update s i (cmds.foldl step (s i))) :=
    ⟨hl,by simpa using (hu.run hl).1,by simp; exact .refl _,fun _ hn => (update_of_ne hn _ _).symm⟩
  exact h.rest (hw.single hi hj).2

theorem Line.realizes (h : Line n D B d) : Realizes n D B (judge B d) (acceptsLine n D d) :=
  ⟨fun hw => h.rest hw,fun _ hw hi hl k => h.visit hw hi hl k⟩

theorem Plan.classify {T : Table} {Q : List Event} (p : Plan n W D T B Q)
    (h : Line n D B d) (hs : Sound D T (judge B d))
    (he : ∀ q ∈ Q, Correct (judge B d) T q) (k : ℕ) :
    ¬ (acceptsLine n D d (p.root.row k) ↔ acceptsLine n D d (p.root.row (k+1))) ↔
      atMarker B T (judge B d) Q k :=
  p.exact h.realizes hs he k

end SmithOdd.Pairing.Schedule
