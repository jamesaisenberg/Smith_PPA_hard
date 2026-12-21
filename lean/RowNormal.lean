import CoreColors

/-! In path coordinates both sorts of holes use the same edge-omission
formula. A hole inside a ring puts the path gap at its marker. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Network Pairing OddPath
variable {F : Frame} {a : ℕ} {v : Move} {u : Color ℕ}

def LineAt (F : Frame) (j : ℕ) (u : Color ℕ) :=
  ∀ i < F.B.size 0, omitEdge j i = false → F.path u i = F.path u (i+1)

theorem line_iff (j : ℕ) :
    F.LineAt j u ↔
    (omitEdge j 0 = false → u 0 = F.row u 0 0) ∧
    (∀ k, k+1 < F.B.size 0 → omitEdge j (k+1) = false → F.row u 0 k = F.row u 0 (k+1)) := by
  constructor
  · intro h
    exact ⟨h 0 (F.B.zero_lt F.B.root),fun k => h (k+1)⟩
  · rintro ⟨h0,h⟩ (_|k) hk
    · exact h0
    · exact h k hk

def gapPos (j : ℕ) := if j = 0 then 0 else j+1

theorem omit_bit {j : ℕ} (h : j = 0 ∨ j % 2 = 1) (k : ℕ) :
    omitEdge (gapPos j) (k+1) = Move.bits j true k := by
  simp only [gapPos,omitEdge,Move.bits,Ring.forced,Ring.alt]
  split_ifs <;> simp_all <;> omega

theorem omit_link (j : ℕ) : omitEdge (gapPos j) 0 = decide (j ≠ 0) := by
  by_cases h : j = 0 <;> simp [gapPos,omitEdge,h]

def Passive (F : Frame) (i : ℕ) (b : Bool) (u : Color ℕ) :=
  F.row u 0 i = F.row u i 0 ∧ F.Round i false (Ring.alt b) (F.row u i)

theorem passive_iff (a : ℕ) (hd : v.Valid F.B) (hr : v.ring = 0)
    {b : ℕ → Bool} (hb : b 0 = true) :
    F.kept (state (F.write a v b)).missing u ↔
    F.LineAt (position v) u ∧ ∀ i ∈ F.B.children, F.Passive i (b i) u := by
  rw [write_rows,line_iff]
  have hl : omitEdge (position v) 0 = (v.marks b).link 0 := by
    rw [show position v = gapPos v.slot from rfl,omit_link]
    simp [Move.marks,Move.atRing,hr]
  have hh (k) : omitEdge (position v) (k+1) = (v.marks b).bit 0 k := by
    rw [show position v = gapPos v.slot from rfl,omit_bit hd.2]
    simp [Move.marks,Move.atRing,hr,hb]
  have hx (i) (hi : i ∈ F.B.children) :
      (v.marks b).link i = false ∧ (v.marks b).bit i = Ring.alt (b i) ∧
      F.B.parent i = F.B.pos 0 i := by
    simp [Board.parent,Move.marks,Move.atRing,hr,F.B.child_ne hi]
    rfl
  simp only [hl,hh]
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨h1 0 F.B.root,h2⟩,fun i hi => ⟨?_,?_⟩⟩
    · have hm := h1 i (F.B.child hi) (hx i hi).1
      rw [(hx i hi).2.2] at hm
      exact hm
    · rw [← (hx i hi).2.1]
      exact h3 i hi
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨?_,h2,fun i hi => ?_⟩
    · intro i hi he
      rcases F.B.mem_rings.mp hi with rfl|hc
      · exact h1 he
      rw [(hx i hc).2.2]
      exact (h3 i hc).1
    · rw [(hx i hi).2.1]
      exact (h3 i hi).2

namespace Matching
variable {A : F.PairedEnds} {d : Code} (h : Matching A a d)
include h
theorem active_iff (hv : F.Hole a v) (hr : v.ring ≠ 0) :
    F.kept (state d).missing u ↔
    F.LineAt (v.ring+1) u ∧
    F.Round v.ring (F.chordBit d v.ring) ((F.B.read d).bit v.ring) (F.row u v.ring) ∧
    ∀ i ∈ F.B.children, i ≠ v.ring → F.Passive i ((F.B.read d).bit i 0) u := by
  let t := F.B.read d
  have hi := (F.B.mem_rings.mp hv.free.1).resolve_left hr
  have hz : v.slot ≠ 0 := fun e => hr (hv.free.2.2.1 e)
  have ht := h.root hv
  have he : v.atRing 0 = v.ring := by simp [Move.atRing,hr.symm]
  rw [Board.Phase,he,ite_eq_right hr] at ht
  have hh := ((Ring.twoGaps_iff (F.B.even _ F.B.root) (Nat.pos_of_ne_zero hr)
    (F.B.bound _ hi) _).mp ht.2).2
  have hx (k) (hk : k < F.B.size 0) :
      t.bit 0 k = omitEdge (v.ring+1) (k+1) := by
    have hbit := omit_bit (.inr (F.B.odd _ hi)) k
    simp only [gapPos,Move.bits,ite_eq_right hr] at hbit
    exact (hh k hk).trans hbit.symm
  have hp (i) (hi : i ∈ F.B.children) (hn : i ≠ v.ring) :
      t.link i = false ∧ F.chordBit d i = false ∧
      ∀ k < F.B.size i, t.bit i k = Ring.alt (t.bit i 0) k := by
    have hh := h.child hv hi
    simp only [show v.atRing i = 0 by simp [Move.atRing,hn,F.B.child_ne hi],
      ite_true,ne_eq,not_true_eq_false,iff_false,Bool.not_eq_true] at hh
    exact hh
  have hd (i) (hi : i ∈ F.B.children) (hn : i ≠ v.ring) :
      F.Round i (F.chordBit d i) (t.bit i) (F.row u i) ↔
        F.Round i false (Ring.alt (t.bit i 0)) (F.row u i) := by
    rw [(hp _ hi hn).2.1]
    unfold Round
    apply and_congr_left
    intro _
    exact forall_congr' fun k => forall_congr' fun hk => by rw [(hp _ hi hn).2.2 k hk]
  rw [read_rows,line_iff]
  have ho : omitEdge (v.ring+1) 0 = true := by simp [omitEdge]
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨by simp [ho],fun k hk h' => h2 k hk ((hx k (by omega)).trans h')⟩,
      h3 _ hi,fun i hi hn => ⟨?_,(hd _ hi hn).mp (h3 i hi)⟩⟩
    have hy := h1 i (F.B.child hi) (hp _ hi hn).1
    rw [Board.parent,ite_eq_right (F.B.child_ne hi)] at hy
    exact hy
  · rintro ⟨⟨_,h2⟩,h3,h4⟩
    refine ⟨?_,fun k hk h' => h2 k hk ((hx k (by omega)).symm.trans h'),?_⟩
    · intro i hj hl
      rcases F.B.mem_rings.mp hj with rfl|hc
      · exact (Bool.false_ne_true.symm ((ht.1.mpr hr).symm.trans hl)).elim
      have hn : i ≠ v.ring := by
        rintro rfl
        have ha := (h.child hv hc).1.mpr (by simp [Move.atRing,hz])
        exact Bool.false_ne_true.symm (ha.symm.trans hl)
      rw [Board.parent,ite_eq_right (F.B.child_ne hc)]
      exact (h4 i hc hn).1
    · intro i hj
      by_cases hn : i = v.ring
      · subst i; exact h3
      exact (hd _ hj hn).mpr (h4 i hj hn).2

end Matching
end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.passive_iff
#print axioms SmithOdd.Short.Geometry.Frame.Matching.active_iff
