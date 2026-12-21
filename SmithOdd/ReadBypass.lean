module
public import SmithOdd.ReadPaint

/-! Old holes lift through a dormant read. The old cycle colors are
unchanged, including when the wire to the dummy was the exposed wire. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

variable (rev : Bool) (wide : 1 < C.r)

def bypass (f : Color ℕ) (i : ℕ) : Bool :=
  let u := if i < 24 then ReadCell.pick rev true i else i
  if u = 30 then f 1 else if u = 31 then f C.r else f 0

theorem bypass_at (f : Color ℕ) {i : ℕ} (hi : i < 6) : C.bypass rev f (24+i) = f 0 := by
  unfold bypass; dsimp only; split_ifs <;> first | rfl | omega

include wide in
theorem bypass_projects (f : Color ℕ) (i : ℕ) (hi : i < 24) :
    let g := C.paste f (C.bypass rev f)
    g (C.cell i) = g (C.cell (ReadCell.pick rev true i)) := by
  have hb := ReadCell.bound rev true ⟨i,hi⟩
  change 24 ≤ ReadCell.pick rev true i ∧ ReadCell.pick rev true i ≤ 31 at hb
  dsimp only
  rw [C.paste_cell _ _ wide (by omega)]
  by_cases h : ReadCell.pick rev true i = 31
  · rw [h,C.cell_p,C.paste_pos _ _ (by have := C.parity.inside; omega)]
    simp [bypass,hi,h]
  · rw [C.paste_cell _ _ wide (by omega)]
    simp [bypass,hi,not_lt.mpr hb.1]

theorem lift_old {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+24) C.l (C.l+6) j c m) (hj : j < C.n)
    (f : Color ℕ) (hf : Respects (C.physical j c m) f) :
    ∃ g, Respects ((C.grow rev wide).physical j c m) g ∧ (∀ i < C.r, g i = f i) ∧
      (∀ i < C.n, g (C.pos i) = f (C.r+i)) ∧ (∀ i < 6, g (C.r+i) = f 0) := by
  let t := C.bypass rev f
  let g := C.paste f t
  have h3 : t 3 = f 1 := by cases rev <;> rfl
  have h30 : t 30 = f 1 := rfl
  have hp (i : ℕ) (hi : i < C.r) : g i = f i := by
    rw [show g i = _ from C.paste_pin f t hi]; split
    · subst i; exact h30
    rfl
  have hs (i : ℕ) (hi : i < 6) : g (C.r+i) = f 0 :=
    (C.paste_read f t hi).trans (C.bypass_at rev f hi)
  refine ⟨g,?_,hp,fun i hi => C.paste_pos f t hi,hs⟩
  obtain ⟨hc,ha,hw⟩ := (C.active_iff f j he.1.ne' c m).mp hf
  have hc' : Respects (C.cycle m) (g ∘ C.embed) := by
    rw [C.cycle_iff] at hc ⊢
    intro i hi hm
    have hl : (if i+1 = C.n then 0 else i+1) < C.n := by split <;> omega
    unfold g
    rw [Function.comp_apply,Function.comp_apply,C.embed_pos,C.embed_pos,
      C.paste_pos _ _ hi,C.paste_pos _ _ hl]
    exact hc i hi hm
  have ht : Respects (signal 24 (!true)) (g ∘ C.cell) := by
    rw [C.signal_iff]
    have hem : Respects [] g := by simp [Respects]
    simp only [signal,Bool.not_true,Bool.false_eq_true,ite_false,respects_cons,hem,and_true]
    rw [hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),hs 4 (by decide),hs 5 (by decide)]
    exact ⟨hs 0 (by decide),rfl,rfl⟩
  have hd : g (C.cell 3) = g 1 :=
    (C.paste_cell f t wide (by decide : 3 < 31)).trans (h3.trans (hp 1 wide).symm)
  obtain ⟨hcy,hcell⟩ := (C.shorten rev wide (C.old_pattern he hj).2 g).mpr
    ⟨hc',hd,ht,C.bypass_projects rev wide f⟩
  rw [C.active_grow rev wide j he.1.ne']
  refine ⟨hcy,fun h => ?_,Raw.agree_on_ends hw ?_,Raw.agree_on_ends hcell ?_⟩
  · unfold g
    rw [C.paste_pos _ _ (lt_trans C.parity.ordered C.parity.inside),
      C.paste_pos _ _ C.parity.inside]; exact ha h
  · intro i hi
    rw [C.on_old rev wide f t he.2.1 hi,Function.comp_apply,redirect]
    by_cases h : i = 1
    · subst i
      simp [show C.n+3 ≠ j by omega,show 1 ≠ C.r+j by omega,h3]
    · simp [h]; split <;> rfl
  · intro i hi
    unfold g
    rw [C.on_cell rev wide f t he.2.1 (ReadCell.small hi),ite_eq_right (by omega),
      Function.comp_apply,C.paste_cell f t wide (ReadCell.small hi)]

end SmithOdd.Hub.ChordRing
