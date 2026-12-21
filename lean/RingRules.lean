import SharedLayout

/-! Omission counts for a child, before using any wiring. Position zero
carries the link. The index zero as a *hole index* means that the hole
is outside this ring. No parity condition on that index is assumed. -/
namespace SmithOdd.Short.Geometry
open Hub ChordParity Network

def tick (i j : ℕ) (b : Bool) : ℕ := if i = j then b.toNat else 0
def prev (n i : ℕ) := if i = 0 then n-1 else i-1
def inside (j : ℕ) := decide (j ≠ 0)

def RingRule (n l r j : ℕ) (link chord : Bool) (skip : ℕ → Bool) :=
  ∀ i < n, (skip (prev n i)).toNat + (skip i).toNat +
    tick i 0 link + tick i l chord + tick i r chord + tick i j (inside j) = 1

variable {n l r j : ℕ} {link chord : Bool} {skip : ℕ → Bool}

private theorem tick_sum {a : ℕ} (ha : a < n) (b : Bool) :
    ∑ i ∈ Finset.range n, tick i a b = b.toNat := by
  simp [tick,Finset.sum_ite_eq',ha]

private theorem prev_sum (hn : 0 < n) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f (prev n i) = ∑ i ∈ Finset.range n, f i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ',Finset.sum_range_succ]
  simp [prev]

theorem link_iff (h : ChordParity.Layout n l r) (hj : j < n)
    (hr : RingRule n l r j link chord skip) : link = inside j := by
  have hc := Finset.sum_congr (rfl : Finset.range n = _) fun i hi =>
    hr i (Finset.mem_range.mp hi)
  have he := h.even
  have hl := h.ordered
  have hi := h.inside
  simp only [Finset.sum_add_distrib, tick_sum hj, tick_sum hi,
    tick_sum (show l < n by omega), tick_sum (show 0 < n by omega),
    prev_sum (show 0 < n by omega) (fun i => (skip i).toNat),
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hc
  cases link <;> cases hq : inside j <;> simp only [hq,Bool.toNat_false,Bool.toNat_true] at hc ⊢ <;>
    omega

private theorem alt_iff (a b : Bool) : a.toNat + b.toNat = 1 ↔ b = !a := by
  cases a <;> cases b <;> decide

private theorem passive_rule (h : ChordParity.Layout n l r) :
    RingRule n l r 0 false chord skip ↔ ChordParity.Passive n l r chord skip := by
  have hl := h.left
  have hr := h.right
  have ho := h.ordered
  have hn := h.inside
  have ln : 0 ≠ l := by omega
  have rn : 0 ≠ r := by omega
  cases chord
  · simp only [RingRule,ChordParity.Passive,Ring.Passive,inside,ne_eq,not_true_eq_false,
      decide_false,Bool.false_eq_true,ite_false,tick,Bool.toNat_false,ite_self,Nat.add_zero,alt_iff]
    constructor
    · intro hrule
      exact ⟨by simpa [prev] using hrule 0 (by omega),
        fun i hi => by simpa [prev] using hrule (i+1) hi⟩
    · rintro ⟨hz,hs⟩ (_|i) hi
      · exact hz
      · simpa [prev] using hs i hi
  · simp only [RingRule,ChordParity.Passive,ite_true,inside,ne_eq,not_true_eq_false,
      decide_false,tick,Bool.toNat_false,Bool.toNat_true,ite_self,Nat.add_zero,Gap]
    have unmarked (i : ℕ) (hl' : i ≠ l) (hr' : i ≠ r) :
        (skip (prev n i)).toNat + (skip i).toNat + (if i = l then 1 else 0) +
          (if i = r then 1 else 0) = 1 ↔ skip i = !skip (prev n i) := by
      simp [hl',hr',alt_iff]
    constructor
    · intro hu
      refine ⟨(unmarked 0 ln rn).mp (hu 0 (by omega)),?_,?_,?_⟩
      · simpa [prev,Ne.symm ln,show l ≠ r by omega] using hu l (by omega)
      · simpa [prev,Ne.symm rn,show r ≠ l by omega] using hu r hn
      · intro i hi a b
        simpa [prev] using (unmarked _ a b).mp (hu (i+1) hi)
    · rintro ⟨hz,⟨hl₁,hl₂⟩,⟨hr₁,hr₂⟩,hs⟩ i hi
      by_cases a : i = l
      · simp [a,prev,Ne.symm ln,hl₁,hl₂,show l ≠ r by omega]
      by_cases b : i = r
      · simp [b,prev,Ne.symm rn,hr₁,hr₂,show r ≠ l by omega]
      apply (unmarked i a b).mpr
      cases i with
      | zero => exact hz
      | succ i => simpa [prev] using hs i hi a b

private theorem active_rule (h : ChordParity.Layout n l r) (hj : 0 < j) (hn : j < n)
    (jl : j ≠ l) (jr : j ≠ r) :
    RingRule n l r j true chord skip ↔ Exit n l r j chord skip := by
  have hl := h.left
  have hr := h.right
  have ho := h.ordered
  have hi := h.inside
  have ln : l ≠ 0 := by omega
  have rn : r ≠ 0 := by omega
  have jn := hj.ne'
  have lr := ho.ne
  simp only [RingRule,Exit,hj,hn,and_iff_right jl,and_iff_right jr,true_and,tick,inside,decide_eq_true jn,
    Bool.toNat_true]
  cases chord
  · simp only [Active,Bool.false_eq_true,ite_false,Ring.TwoGaps,Bool.toNat_false,ite_self,Nat.add_zero]
    constructor
    · intro hu
      have hz := hu 0 (by omega)
      have hx := hu j hn
      simp [prev,Ne.symm jn] at hz
      simp [prev,jn] at hx
      refine ⟨hz.2,hz.1,hx.1,hx.2,fun i hi' a => ?_⟩
      simpa [prev,a,alt_iff] using hu (i+1) hi'
    · rintro ⟨hz,he,hu,hv,hs⟩ (_|i) hi'
      · simp [prev,Ne.symm jn,hz,he]
      by_cases a : i+1 = j
      · simp [a,prev,jn,hu,hv]
      simpa [prev,a,alt_iff] using hs i hi' a
  · simp only [Active,ite_true,Gap,Bool.toNat_true]
    constructor
    · intro hu
      have hz := hu 0 (by omega)
      simp [prev,Ne.symm jn,Ne.symm ln,Ne.symm rn] at hz
      refine ⟨hz.2,hz.1,?_,?_,?_,?_⟩
      · simpa [prev,ln,lr,Ne.symm jl] using hu l (by omega)
      · simpa [prev,rn,Ne.symm lr,Ne.symm jr] using hu r hi
      · simpa [prev,jn,jl,jr] using hu j hn
      · intro i hi' a b c
        simpa [prev,a,b,c,alt_iff] using hu (i+1) hi'
    · rintro ⟨hz,he,⟨hl₁,hl₂⟩,⟨hr₁,hr₂⟩,⟨hj₁,hj₂⟩,hs⟩ (_|i) hi'
      · simp [prev,Ne.symm jn,Ne.symm ln,Ne.symm rn,hz,he]
      by_cases a : i+1 = l
      · simp [a,prev,ln,lr,Ne.symm jl,hl₁,hl₂]
      by_cases b : i+1 = r
      · simp [b,prev,rn,Ne.symm lr,Ne.symm jr,hr₁,hr₂]
      by_cases c : i+1 = j
      · simp [c,prev,jn,jl,jr,hj₁,hj₂]
      simpa [prev,a,b,c,alt_iff] using hs i hi' a b c

/-- The link is absent exactly in the hit child. With the link kept the
chord must be kept too. With it missing the exit has the forced pattern. -/
theorem ring_iff (h : ChordParity.Layout n l r) (hn : j < n) (jl : j ≠ l) (jr : j ≠ r) :
    RingRule n l r j link chord skip ↔
    link = inside j ∧
      if j = 0 then chord = false ∧ ∀ i < n, skip i = Ring.alt (skip 0) i
      else Exit n l r j chord skip := by
  have ha : RingRule n l r j link chord skip ↔
      link = inside j ∧ RingRule n l r j (inside j) chord skip :=
    ⟨fun ht => ⟨link_iff h hn ht, (link_iff h hn ht) ▸ ht⟩,by rintro ⟨rfl,ht⟩; exact ht⟩
  rw [ha]
  apply and_congr_right
  intro _
  by_cases hj : j = 0
  · subst j
    simpa [inside] using (passive_rule (skip := skip) (chord := chord) h).trans
      (ChordParity.passive_iff h chord)
  · simpa [inside,hj] using active_rule (skip := skip) (chord := chord) h
      (Nat.pos_of_ne_zero hj) hn jl jr

theorem passive_iff (h : ChordParity.Layout n l r) :
    RingRule n l r 0 link chord skip ↔ link = false ∧ chord = false ∧
      ∀ i < n, skip i = Ring.alt (skip 0) i := by
  have := h.left
  have := h.right
  have hl := h.ordered
  have hi := h.inside
  simpa [inside] using ring_iff (link := link) (chord := chord) (skip := skip)
    h (j := 0) (by omega) (by have := h.left; omega) (by omega)

theorem active_iff (h : ChordParity.Layout n l r) (hj : 0 < j) (hn : j < n)
    (jl : j ≠ l) (jr : j ≠ r) :
    RingRule n l r j link chord skip ↔ link = true ∧ Exit n l r j chord skip := by
  simpa [inside,hj.ne'] using ring_iff (link := link) (chord := chord) (skip := skip) h hn jl jr

theorem lost_chord (k : ℕ) (hj : 0 < j) (hn : j < 34 + 8*k)
    (jl : j ≠ 11) (jr : j ≠ 17) :
    (∃ s, RingRule (34 + 8*k) 11 17 j true true s) ↔
      j = 12 ∨ j = 14 ∨ j = 16 := by
  have h : ChordParity.Layout (34+8*k) 11 17 := ⟨by omega,rfl,rfl,by decide,by omega⟩
  simp only [active_iff h hj hn jl jr,ChordParity.active_iff h,ite_true,true_and]
  constructor
  · rintro ⟨_,_,_,_,_⟩; omega
  · intro ht
    exact ⟨fourForced 11 17 j,by omega,by omega,by omega,fun _ _ => rfl⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.ring_iff
#print axioms SmithOdd.Short.Geometry.lost_chord
