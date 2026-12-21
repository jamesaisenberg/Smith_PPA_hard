module
public import SmithOdd.ReadBypass

/-! A hole inside a new read leaves the old cycle in the second
passive phase with the entry link removed. The color of that entry
path is determined by the wire at the fourth new position. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

variable (rev : Bool) (wide : 1 < C.r)

def isolated (S : ResponseSpec C) :=
  ∀ q a : Bool, Respects (S.target false) (fun i => if i < 2 then q else a)

theorem isolated_grow (S : ResponseSpec C) (hs : C.isolated S) :
    (C.grow rev wide).isolated (C.growResponse rev wide S) := by
  intro q a
  apply respects_append.mpr
  refine ⟨hs q a,?_⟩
  simp [Respects,signal,show ¬ C.r ≤ 1 by omega,show C.r ≠ 0 by omega]

theorem isolated_base : base.isolated baseResponse := by
  intro q a
  change Respects (ChordCore.target true) _
  simp [ChordCore.target,signal,Respects]

structure Interior (q a : Bool) (f : Color ℕ) : Prop where
  zero : f 0 = false
  dummy : f 1 = q
  other : ∀ i, 2 ≤ i → i < C.r → f i = a
  entry : f C.r = q
  path : Respects (C.cycle (Ring.alt false)) f
  edge : f (C.r+C.l) = f (C.r+(C.l+6))
  wires : Respects C.body f

include wide in
theorem interior (S : ResponseSpec C) (hs : C.isolated S) (q a : Bool) :
    ∃ f, C.Interior q a f := by
  let v := fun i : ℕ => if i < 2 then q else a
  let g : Color ℕ := fun i => if i < C.r then v i else v (S.project false (i-C.r))
  have h (i) (hi : i < C.r) : g i = v i := ite_eq_left hi
  have hg : Respects (C.physical 0 false (Ring.alt false)) g := by
    rw [S.realizes]
    refine ⟨Raw.agree_on_ends (hs q a) (fun _ hi => h _ (S.terminal _ _ hi)),?_⟩
    intro i hi; rw [h _ (S.bound false i hi)]
    simp [g]
  simp only [physical,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,chord,
    respects_append,respects_cons] at hg
  obtain ⟨⟨hc,he,_⟩,ha,hw⟩ := hg
  let f := Function.update g 0 false
  have hp (i : ℕ) (hi : 0 < i) : f i = g i := Function.update_of_ne hi.ne' _ _
  refine ⟨f,Function.update_self ..,(hp _ (by decide)).trans (h 1 wide),?_,?_,?_,?_,?_⟩
  · intro i hl hi; rw [hp _ (by omega),h _ hi]; exact ite_eq_right (by omega)
  · rw [hp _ C.many,← ha]; exact h _ C.many
  · rw [C.cycle_iff] at hc ⊢
    intro i hi hm; rw [hp _ (by omega),hp _ (by omega)]; exact hc i hi hm
  · rw [hp _ (by omega),hp _ (by omega)]; exact he
  · exact Raw.agree_on_ends hw (fun _ hi => hp _ (C.body_bound hi).1)

theorem new_cycle {k : ℕ}
    {m : ℕ → Bool} (hm : ∀ i < C.n, m i = Ring.alt false i)
    (ht : ∀ i < 24, m (C.n+i) = Ring.forced k i)
    (f t : Color ℕ) (hf : Respects (C.cycle (Ring.alt false)) f)
    (hs : ReadCell.sectionOK (Ring.forced k) t) (he : t 23 = f C.r) :
    Respects ((C.grow rev wide).cycle m) (C.paste f t) := by
  have := C.parity.inside
  have := C.parity.even
  rw [C.longer]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi hmi
    rw [C.cycle_iff] at hf
    rw [hm i (by omega)] at hmi
    rw [C.paste_pos _ _ (by omega),C.paste_pos _ _ hi]
    simpa only [ite_eq_right (show i+1 ≠ C.n by omega)] using hf i (by omega) hmi
  · intro i hi hmi
    simp only [ht i (by omega)] at hmi
    rw [Function.comp_apply,Function.comp_apply,C.paste_cell _ _ wide (by omega),
      C.paste_cell _ _ wide (by omega)]
    exact hs i hi hmi
  · rw [hm _ (by omega),Ring.alt,ite_eq_right (by omega)]
    simp
  · intro _
    rw [C.paste_cell _ _ wide (by decide),C.cell_p,C.paste_pos _ _ (by omega),he,Nat.add_zero]

theorem lift_new (S : ResponseSpec C) (hs : C.isolated S)
    {k : ℕ} (hk : k < 24) (ho : k%2 = 1)
    {m : ℕ → Bool} (hm : ∀ i < C.n, m i = Ring.alt false i)
    (ht : ∀ i < 24, m (C.n+i) = Ring.forced k i) :
    let t := ReadCell.paint rev k
    ∃ g, Respects ((C.grow rev wide).physical (C.n+k) false m) g ∧
      g 0 = false ∧ (∀ i, 0 < i → i < C.r → g i = t 30) ∧
      (∀ i < 6, g (C.r+i) = t (24+i)) ∧
      ∃ i < (C.r+6)+(C.n+24), g i = true := by
  let t := ReadCell.paint rev k
  obtain ⟨hw,hc,hq,_,_,_,_,i,hi,hn⟩ := ReadCell.active rev hk ho
  obtain ⟨f,hf⟩ := C.interior wide S hs (ReadCell.redirect k t 3) (t 30)
  have hj : C.n+k ≠ 0 := by omega
  have hl : C.n+k < C.n+24 := by omega
  have ha : t 23 = f C.r := hq.trans hf.entry.symm
  refine ⟨C.paste f t,?_,(C.paste_zero f t).trans hf.zero,?_,fun _ h => C.paste_read f t h,
    C.cell i,?_,(C.paste_cell f t wide hi).trans hn⟩
  · rw [C.active_grow rev wide _ hj]
    refine ⟨C.new_cycle rev wide hm ht f t hf.path hc ha,?_,Raw.agree_on_ends hf.wires ?_,
      Raw.agree_on_ends hw ?_⟩
    · intro _
      rw [C.paste_pos _ _ (lt_trans C.parity.ordered C.parity.inside),
        C.paste_pos _ _ C.parity.inside]
      exact hf.edge
    · intro u hu
      have := C.body_bound hu
      rw [C.on_old rev wide f t hl hu,hf.zero,ite_eq_right (show u ≠ C.r+(C.n+k) by omega)]
      split
      · subst u; simp only [hf.dummy,ReadCell.redirect,Nat.add_right_inj]
      rfl
    · intro u hu
      simp only [C.on_cell rev wide f t hl (ReadCell.small hu),Nat.add_right_inj,hf.zero,ReadCell.redirect,t]
  · intro u hu hu'
    rw [C.paste_pin f t hu']; split
    · rfl
    exact hf.other _ (by omega) hu'
  · unfold cell pos; split_ifs <;> omega

end SmithOdd.Hub.ChordRing
