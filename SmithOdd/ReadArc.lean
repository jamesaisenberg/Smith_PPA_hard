module
public import SmithOdd.ReadMount

/-! Split the cycle at its old last edge. For an old hole the new
interval is always in the bypass pattern, including the chord-open case. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

variable (rev : Bool) (wide : 1 < C.r)

def path (m : ℕ → Bool) (g : Color ℕ) :=
  ∀ i, i+1 < C.n → m i = false → g (C.pos i) = g (C.pos (i+1))

theorem whole (m : ℕ → Bool) (g : Color ℕ) :
    Respects (C.cycle m) (g ∘ C.embed) ↔
    C.path m g ∧ (m (C.n-1) = false → g (C.pos (C.n-1)) = g (C.pos 0)) := by
  have := C.parity.inside
  rw [C.cycle_iff]; simp only [Function.comp_apply,embed_pos]
  constructor
  · exact fun h => ⟨fun i hi => by simpa [show i+1 ≠ C.n by omega] using h i (by omega),
      by simpa [show C.n-1+1 = C.n by omega] using h (C.n-1) (by omega)⟩
  · rintro ⟨hp,hl⟩ i hi
    split
    · rw [show i = C.n-1 by omega]; exact hl
    exact hp i (by omega)

theorem longer (m : ℕ → Bool) (g : Color ℕ) :
    Respects ((C.grow rev wide).cycle m) g ↔
      C.path m g ∧ ReadCell.sectionOK (fun i => m (C.n+i)) (g ∘ C.cell) ∧
      (m (C.n-1) = false → g (C.pos (C.n-1)) = g (C.cell 0)) ∧
      (m (C.n+23) = false → g (C.cell 23) = g (C.cell 31)) := by
  have := C.parity.inside
  rw [cycle_iff]
  change (∀ i < C.n+24, m i = false →
    g (C.pos i) = g (C.pos (if i+1 = C.n+24 then 0 else i+1))) ↔ _
  constructor
  · intro h
    refine ⟨fun i hi => by simpa only [ite_eq_right (show i+1 ≠ C.n+24 by omega)] using h i (by omega),?_,?_,?_⟩
    · intro i hi hm
      simp only [Function.comp_apply,C.cell_pos (show i < 24 by omega),C.cell_pos (show i+1 < 24 by omega)]
      have h' := h (C.n+i) (by omega) hm
      rw [ite_eq_right (by omega),Nat.add_assoc] at h'; exact h'
    · simpa [show C.n-1+1 = C.n by omega,cell] using h (C.n-1) (by omega)
    · simpa [cell] using h (C.n+23) (by omega)
  · rintro ⟨hp,hg,h1,h2⟩ i hi hm
    by_cases hl : i+1 < C.n
    · rw [ite_eq_right (by omega)]; exact hp i hl hm
    by_cases he : i+1 = C.n
    · rw [ite_eq_right (by omega),he,show i = C.n-1 by omega]
      exact h1 (by rwa [show C.n-1 = i by omega])
    obtain ⟨k,rfl⟩ : ∃ k, i = C.n+k := ⟨i-C.n,by omega⟩
    split
    · have hk : k = 23 := by omega
      subst k; exact h2 hm
    have hk : k < 23 := by omega
    have h := hg k hk hm
    rw [Function.comp_apply,Function.comp_apply,C.cell_pos (by omega),C.cell_pos (by omega)] at h
    exact h

def tailPattern (m : ℕ → Bool) (b : Bool) :=
  m (C.n-1) = (!b) ∧ ∀ i < 24, m (C.n+i) = Ring.alt b i

theorem alt_pattern (b : Bool) : C.tailPattern (Ring.alt b) b := by
  have := C.parity.inside
  have := C.parity.even
  constructor
  · simp [Ring.alt,show (C.n-1)%2 ≠ 0 by omega]
  · intro i _; simp [Ring.alt,show (C.n+i)%2 = i%2 by omega]

theorem old_pattern {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+24) C.l (C.l+6) j c m) (hj : j < C.n) :
    ChordParity.Exit C.n C.l (C.l+6) j c m ∧ C.tailPattern m true := by
  have := C.parity.inside
  have := C.parity.even
  have := C.parity.right
  have hp : ChordParity.Layout (C.n+24) C.l (C.l+6) :=
    ⟨by omega,C.parity.left,C.parity.right,C.parity.ordered,by omega⟩
  rw [ChordParity.active_iff hp] at he
  rw [ChordParity.active_iff C.parity]
  cases c
  · change 0 < j ∧ j < C.n+24 ∧ j ≠ C.l ∧ j ≠ C.l+6 ∧ j%2 = 1 ∧ _ at he
    obtain ⟨h₁,_,h₂,h₃,ho,h⟩ := he
    refine ⟨⟨h₁,hj,h₂,h₃,ho,fun i hi => h i (by omega)⟩,?_,?_⟩
    · rw [h _ (by omega),Ring.forced,ite_eq_right (by omega),Ring.alt,ite_eq_left (by omega)]; rfl
    · intro i hi
      rw [h _ (by omega),Ring.forced,ite_eq_right (by omega)]
      unfold Ring.alt; split_ifs <;> first | rfl | omega
  · change C.l < j ∧ j < C.l+6 ∧ j%2 = 0 ∧ _ at he
    obtain ⟨hl,hr,ho,h⟩ := he
    refine ⟨⟨hl,hr,ho,fun i hi => h i (by omega)⟩,?_,?_⟩
    · rw [h _ (by omega),ChordParity.fourForced,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),Ring.alt,ite_eq_left (by omega)]; rfl
    · intro i hi
      rw [h _ (by omega),ChordParity.fourForced,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)]
      unfold Ring.alt; split_ifs <;> first | rfl | omega

theorem shorten {m : ℕ → Bool} {b : Bool} (hm : C.tailPattern m b) (g : Color ℕ) :
    Respects ((C.grow rev wide).cycle m) g ∧ Respects (ReadCell.wires rev) (g ∘ C.cell) ↔
    Respects (C.cycle m) (g ∘ C.embed) ∧ g (C.cell 3) = g 1 ∧
      Respects (signal 24 (!b)) (g ∘ C.cell) ∧
      ∀ i < 24, g (C.cell i) = g (C.cell (ReadCell.pick rev b i)) := by
  have he : ReadCell.sectionOK (fun i => m (C.n+i)) (g ∘ C.cell) ↔
      ReadCell.sectionOK (Ring.alt b) (g ∘ C.cell) := by
    apply forall_congr'; intro i; apply forall_congr'; intro hi
    simp only [hm.2 i (by omega)]
  have h := ReadCell.passive rev b (g ∘ C.cell) (g (C.pos (C.n-1)))
  rw [C.longer,C.whole,he,hm.1,hm.2 23 (by decide)]
  rw [ReadCell.internal] at h
  simp only [Function.comp_apply,cell_p,cell_d,show Ring.alt b 23 = (!b) by rfl,
    Bool.not_eq_false'] at h ⊢
  tauto

theorem new_pattern {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+24) C.l (C.l+6) j c m) (hj : C.n ≤ j) :
    ∃ k < 24, k%2 = 1 ∧ j = C.n+k ∧ c = false ∧
      (∀ i < C.n, m i = Ring.alt false i) ∧ ∀ i < 24, m (C.n+i) = Ring.forced k i := by
  have := C.parity.inside
  have := C.parity.even
  have hp : ChordParity.Layout (C.n+24) C.l (C.l+6) :=
    ⟨by omega,C.parity.left,C.parity.right,C.parity.ordered,by omega⟩
  rw [ChordParity.active_iff hp] at he
  cases c
  · change 0 < j ∧ j < C.n+24 ∧ j ≠ C.l ∧ j ≠ C.l+6 ∧ j%2 = 1 ∧ _ at he
    obtain ⟨_,hl,_,_,ho,h⟩ := he
    obtain ⟨k,rfl⟩ : ∃ k, j = C.n+k := ⟨j-C.n,by omega⟩
    refine ⟨k,by omega,by omega,rfl,rfl,?_,?_⟩
    · intro i hi; rw [h _ (by omega),Ring.forced,ite_eq_left (by omega)]
    · intro i hi
      rw [h _ (by omega)]
      simp [Ring.forced,Ring.alt,show C.n+i-(C.n+k) = i-k by omega,show (C.n+i)%2 = i%2 by omega]
  · have h : j < C.l+6 := he.2.1
    omega

end SmithOdd.Hub.ChordRing
