module
public import EightPassive

/-! Old holes extend across the extra read. For a new hole color the entire old ring uniformly. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

def eightPaste (f t : Color ℕ) (u : ℕ) :=
  if u < C.r then f u
  else if u < C.r+6 then t (8+(u-C.r))
  else if u < C.pos C.n then f (u-6) else t (u-C.pos C.n)

variable (f t : Color ℕ)

theorem eightPaste_pin {i : ℕ} (hi : i < C.r) :
    C.eightPaste f t i = f i := ite_eq_left hi

@[simp] theorem eightPaste_zero : C.eightPaste f t 0 = f 0 := C.eightPaste_pin f t C.many

theorem eightPaste_read {i : ℕ} (hi : i < 6) :
    C.eightPaste f t (C.r+i) = t (8+i) := by
  rw [eightPaste,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem eightPaste_pos {i : ℕ} (hi : i < C.n) : C.eightPaste f t (C.pos i) = f (C.r+i) := by
  unfold eightPaste pos; split_ifs <;> first | omega | congr 1; omega

theorem eightPaste_cell {i : ℕ} (hi : i < 14) :
    C.eightPaste f t (C.eightCell i) = t i := by
  by_cases h : i < 8
  · rw [C.eightCell_pos h]; unfold eightPaste pos
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    congr 1; omega
  obtain ⟨k,rfl⟩ : ∃ k, i = 8+k := ⟨i-8,by omega⟩
  rw [C.eightCell_pin (by omega),C.eightPaste_read _ _ (by omega)]

theorem eightActive_grow (j : ℕ) (hj : j ≠ 0) (c : Bool) (m : ℕ → Bool) (g : Color ℕ) :
    Respects ((C.eightGrow).physical j c m) g ↔ Respects ((C.eightGrow).cycle m) g ∧
      (c = false → g (C.pos C.l) = g (C.pos (C.l+6))) ∧
      Respects C.body ((g ∘ (C.eightGrow).redirect j) ∘ C.eightEmbed) ∧
      Respects Eight.wires ((g ∘ (C.eightGrow).redirect j) ∘ C.eightCell) := by
  rw [active_iff _ _ _ hj]
  change _ ∧ _ ∧ Respects (C.eightAppendBody) _ ↔ _
  rw [eightAppendBody,respects_append,Tape.rename_respects,Tape.rename_respects]
  rfl

theorem eightOn_cell {j i : ℕ} (hj : j < C.n+8) (hi : i < 14) :
    ((C.eightPaste f t ∘ (C.eightGrow).redirect j) ∘ C.eightCell) i =
      if C.n+i = j then f 0 else t i := by
  have hh : C.eightCell i = C.pos j ↔ C.n+i = j := by
    have := C.many
    unfold eightCell pos; split_ifs <;> omega
  change C.eightPaste f t (if C.eightCell i == C.pos j then 0 else C.eightCell i) = _
  simp only [beq_iff_eq,hh]
  split
  · exact C.eightPaste_zero f t
  · exact C.eightPaste_cell f t hi

theorem eightOn_old {j i : ℕ} (_hj : j < C.n+8) (hi : i ∈ ends C.body) :
    ((C.eightPaste f t ∘ (C.eightGrow).redirect j) ∘ C.eightEmbed) i =
      if i = C.r+j then f 0 else f i := by
  change C.eightPaste f t (if C.eightEmbed i == C.pos j then 0 else C.eightEmbed i) = _
  by_cases hu : i < C.r
  · rw [C.eightEmbed_pin hu,ite_eq_right (by simp [pos,show i ≠ C.r+6+j by omega]),
      C.eightPaste_pin f t hu,ite_eq_right (by omega)]
  · have := C.body_bound hi
    obtain ⟨l,rfl⟩ : ∃ l, i = C.r+l := ⟨i-C.r,by omega⟩
    rw [C.eightEmbed_pos]
    have he : C.pos l = C.pos j ↔ l = j := by unfold pos; omega
    simp only [beq_iff_eq,he,Nat.add_right_inj]
    split
    · exact C.eightPaste_zero f t
    · exact C.eightPaste_pos f t (by omega)

def eightBypass (f : Color ℕ) (i : ℕ) : Bool :=
  let u := if i < 8 then Eight.pick true i else i
  if u = 14 then f C.r else f 0

theorem eightBypass_at (f : Color ℕ) {i : ℕ} (hi : i < 6) : C.eightBypass f (8+i) = f 0 := by
  unfold eightBypass; dsimp only; split_ifs <;> first | rfl | omega

theorem eightBypass_projects (f : Color ℕ) (i : ℕ) (hi : i < 8) :
    let g := C.eightPaste f (C.eightBypass f)
    g (C.eightCell i) = g (C.eightCell (Eight.pick true i)) := by
  have hb := Eight.bound true ⟨i,hi⟩
  change 8 ≤ Eight.pick true i ∧ Eight.pick true i ≤ 14 at hb
  dsimp only
  rw [C.eightPaste_cell _ _ (by omega)]
  by_cases h : Eight.pick true i = 14
  · rw [h,C.eightCell_p,C.eightPaste_pos _ _ (by have := C.parity.inside; omega)]
    simp [eightBypass,hi,h]
  · rw [C.eightPaste_cell _ _ (by omega)]
    simp [eightBypass,hi,not_lt.mpr hb.1]

theorem eightLift_old {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+8) C.l (C.l+6) j c m) (hj : j < C.n)
    (f : Color ℕ) (hf : Respects (C.physical j c m) f) :
    ∃ g, Respects ((C.eightGrow).physical j c m) g ∧ (∀ i < C.r, g i = f i) ∧
      (∀ i < C.n, g (C.pos i) = f (C.r+i)) ∧ (∀ i < 6, g (C.r+i) = f 0) := by
  let t := C.eightBypass f
  let g := C.eightPaste f t
  have hp (i : ℕ) (hi : i < C.r) : g i = f i := C.eightPaste_pin f t hi
  have hs (i : ℕ) (hi : i < 6) : g (C.r+i) = f 0 :=
    (C.eightPaste_read f t hi).trans (C.eightBypass_at f hi)
  refine ⟨g,?_,hp,fun i hi => C.eightPaste_pos f t hi,hs⟩
  obtain ⟨hc,ha,hw⟩ := (C.active_iff f j he.1.ne' c m).mp hf
  have hc' : Respects (C.cycle m) (g ∘ C.eightEmbed) := by
    rw [C.cycle_iff] at hc ⊢
    intro i hi hm
    have hl : (if i+1 = C.n then 0 else i+1) < C.n := by split <;> omega
    unfold g
    rw [Function.comp_apply,Function.comp_apply,C.eightEmbed_pos,C.eightEmbed_pos,
      C.eightPaste_pos _ _ hi,C.eightPaste_pos _ _ hl]
    exact hc i hi hm
  have ht : Respects (signal 8 (!true)) (g ∘ C.eightCell) := by
    rw [C.eightSignal_iff]
    have hem : Respects [] g := by simp [Respects]
    simp only [signal,Bool.not_true,Bool.false_eq_true,ite_false,respects_cons,hem,and_true]
    rw [hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),hs 4 (by decide),hs 5 (by decide)]
    exact ⟨hs 0 (by decide),rfl,rfl⟩
  obtain ⟨hcy,hcell⟩ := (C.eightShorten (C.eightOld_pattern he hj).2 g).mpr
    ⟨hc',ht,C.eightBypass_projects f⟩
  rw [C.eightActive_grow j he.1.ne']
  refine ⟨hcy,fun h => ?_,Raw.agree_on_ends hw ?_,Raw.agree_on_ends hcell ?_⟩
  · unfold g
    rw [C.eightPaste_pos _ _ (lt_trans C.parity.ordered C.parity.inside),
      C.eightPaste_pos _ _ C.parity.inside]; exact ha h
  · intro i hi
    rw [C.eightOn_old f t he.2.1 hi,Function.comp_apply,redirect]
    simp only [beq_iff_eq]; split <;> rfl
  · intro i hi
    unfold g
    rw [C.eightOn_cell f t he.2.1 (Eight.small hi),ite_eq_right (by omega),
      Function.comp_apply,C.eightPaste_cell f t (Eight.small hi)]

theorem eightNew_cycle {k : ℕ}
    {m : ℕ → Bool} (hm : ∀ i < C.n, m i = Ring.alt false i)
    (ht : ∀ i < 8, m (C.n+i) = Ring.forced k i)
    (f t : Color ℕ) (hf : Respects (C.cycle (Ring.alt false)) f)
    (hs : Eight.sectionOK (Ring.forced k) t) (he : t 7 = f C.r) :
    Respects ((C.eightGrow).cycle m) (C.eightPaste f t) := by
  have := C.parity.inside
  have := C.parity.even
  rw [C.eightLonger]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi hmi
    rw [C.cycle_iff] at hf
    rw [hm i (by omega)] at hmi
    rw [C.eightPaste_pos _ _ (by omega),C.eightPaste_pos _ _ hi]
    simpa only [ite_eq_right (show i+1 ≠ C.n by omega)] using hf i (by omega) hmi
  · intro i hi hmi
    simp only [ht i (by omega)] at hmi
    rw [Function.comp_apply,Function.comp_apply,C.eightPaste_cell _ _ (by omega),
      C.eightPaste_cell _ _ (by omega)]
    exact hs i hi hmi
  · rw [hm _ (by omega),Ring.alt,ite_eq_right (by omega)]
    simp
  · intro _
    rw [C.eightPaste_cell _ _ (by decide),C.eightCell_p,C.eightPaste_pos _ _ (by omega),he,Nat.add_zero]

theorem eightLift_new
    {k : ℕ} (hk : k < 8) (ho : k%2 = 1)
    {m : ℕ → Bool} (hm : ∀ i < C.n, m i = Ring.alt false i)
    (ht : ∀ i < 8, m (C.n+i) = Ring.forced k i) :
    let t := Eight.paint k
    ∃ g, Respects ((C.eightGrow).physical (C.n+k) false m) g ∧
      g 0 = false ∧ (∀ i, 0 < i → i < C.r → g i = true) ∧
      (∀ i < 6, g (C.r+i) = t (8+i)) ∧
      ∃ i < (C.r+6)+(C.n+8), g i = true := by
  let t := Eight.paint k
  obtain ⟨hw,hc,hq,_,_,_,_⟩ := Eight.active hk ho
  let f := fun i : ℕ => decide (i ≠ 0)
  have hf : f C.r = true := by simp [f,C.many.ne']
  have hf' (i : ℕ) : f (C.r+i) = true := by simp [f,C.many.ne']
  have hp : Respects (C.cycle (Ring.alt false)) f := by
    rw [C.cycle_iff]; intros; rw [hf',hf']
  have hn := C.parity.inside
  have hj : C.n+k ≠ 0 := by omega
  have hl : C.n+k < C.n+8 := by omega
  have ha : t 7 = f C.r := hq.trans hf.symm
  refine ⟨C.eightPaste f t,?_,C.eightPaste_zero f t,?_,fun _ h => C.eightPaste_read f t h,
    C.eightCell 7,?_,(C.eightPaste_cell f t (by decide : 7 < 14)).trans hq⟩
  · rw [C.eightActive_grow _ hj]
    refine ⟨C.eightNew_cycle hm ht f t hp hc ha,?_,?_,Raw.agree_on_ends hw ?_⟩
    · intro _
      rw [C.eightPaste_pos _ _ (lt_trans C.parity.ordered C.parity.inside),
        C.eightPaste_pos _ _ C.parity.inside,hf',hf']
    · apply Raw.agree_on_ends (f := fun _ => true) (by intro u hu; rfl)
      intro u hu
      have := C.body_bound hu
      rw [C.eightOn_old f t hl hu,ite_eq_right (show u ≠ C.r+(C.n+k) by omega)]
      simp [f,this.1.ne']
    · intro u hu
      simp only [C.eightOn_cell f t hl (Eight.small hu),Nat.add_right_inj,Eight.redirect,t]
      rfl
  · intro u hu hu'
    rw [C.eightPaste_pin f t hu']; simp [f,hu.ne']
  · rw [C.eightCell_pos (by decide)]; unfold pos; omega

end SmithOdd.Hub.ChordRing
