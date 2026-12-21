import LocalCover

/-! A hole is either at the start, on the free part of the root, or at
a non-entry, non-tip ring position. The first position following the
start is ruled out by the degree-one core neighborhood of the start. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Cslib.Complexity
variable {F : Frame} {A : F.PairedEnds} {a : ℕ} {d : Code} {v : Move}

theorem free_image (ha : a ∈ F.ends) :
    (F.atCore a = F.first ∨ F.atCore a ∈ F.B.free) ∧ ¬ F.Tip (F.atCore a) := by
  rcases (F.mem_ends _).mp ha with rfl|rfl|⟨hf,ht⟩
  · simp only [atCore,ite_true]
    exact ⟨.inr F.last_free,F.root_clear F.end_lt⟩
  · rw [F.normal F.first_mem]
    exact ⟨.inl rfl,F.root_clear (F.B.zero_lt F.B.root)⟩
  · rw [F.normal (F.B.free_core hf)]
    exact ⟨.inr hf,ht⟩

structure Hole (F : Frame) (a : ℕ) (v : Move) : Prop where
  port : a ∈ F.ends
  free : v.Free F.B
  label : v.label F.B = F.atCore a

theorem Hole.tips (hv : F.Hole a v) {i : ℕ} (hi : i ∈ F.B.children) :
    v.atRing i ≠ 11 ∧ v.atRing i ≠ 17 := by
  have hn := (free_image hv.port).2
  have hi0 := F.B.child_ne hi
  by_cases he : i = v.ring
  · have hz : v.slot ≠ 0 := fun h => hi0 (he.trans (hv.free.2.2.1 h))
    rw [← hv.label,Move.label,ite_eq_right hz,← he] at hn
    simp only [Move.atRing,ite_eq_left he]
    exact ⟨fun h => hn ⟨i,hi,.inl (congrArg _ h)⟩,fun h => hn ⟨i,hi,.inr (congrArg _ h)⟩⟩
  · simp [Move.atRing,he,hi0]

namespace Matching
variable (h : Matching A a d)
include h

theorem hole (ha : a ∈ F.ends) : ∃ v, F.Hole a v := by
  have hf : F.atCore a ∈ F.B.free := by
    rcases (free_image ha).1 with he|he
    · have hz : 0 ≠ F.atCore a := by rw [he]; exact (F.B.pos_ne _ _).symm
      have hn : ¬F.Tip 0 := by
        rintro ⟨i,_,hh|hh⟩ <;> exact F.B.pos_ne _ _ hh.symm
      obtain ⟨y,hy,_⟩ := (h.plain F.B.zero_core hn).2 hz
      have he' : y = F.atCore a := ((F.B.zero_adj _).mp hy.2).trans he.symm
      exact (Hub.Layout.MatchingExcept.uncovered h 0
        (he' ▸ Hub.Layout.MatchingExcept.symm h hy.1)).elim
    · exact he
  obtain ⟨v,hv,he⟩ := Move.exists_move hf
  exact ⟨v,ha,hv,he⟩

omit h in
theorem rule (hv : F.Hole a v) {i k : ℕ} (hi : i ∈ F.B.rings) (hk : k < F.B.size i)
    (hc : Covered (F.projection d) (F.atCore a) (F.B.pos i k)) :
    F.B.Rule (v.label F.B) (F.B.read d) i k := by
  apply ((F.records d).rule_iff hv.free.mem hi hk).mp
  rwa [hv.label]

theorem counts (hv : F.Hole a v) {i : ℕ} (hi : i ∈ F.B.children) :
    RingRule (F.B.size i) 11 17 (v.atRing i) ((F.B.read d).link i)
      (F.chordBit d i) ((F.B.read d).bit i) := by
  let t := F.B.read d
  let j := v.atRing i
  have ht := F.B.child hi
  have hj := hv.tips hi
  have h₁ : j ≠ 11 := hj.1
  have h₂ : j ≠ 17 := hj.2
  change RingRule _ _ _ j (t.link i) _ (t.bit i)
  intro k hk
  change (t.bit i (F.B.prev i k)).toNat + (t.bit i k).toNat + _ + _ + _ + _ = _
  by_cases hs : F.chordBit d i = true ∧ (k = 11 ∨ k = 17)
  · have hg := h.tip_gap hi hs.1 hs.2
    have hk' : k ≠ 0 := by omega
    have he : k ≠ j := by omega
    have hprev : F.B.prev i k = k-1 := by simp [Board.prev,hk']
    rw [hprev]
    change t.bit i (k-1) = false ∧ t.bit i k = false at hg
    rw [hg.1,hg.2]
    rcases hs with ⟨hc,rfl|rfl⟩ <;> simp [tick,he,hc]
  have hc : F.chordBit d i = false ∨ k ≠ 11 ∧ k ≠ 17 := by
    by_cases he : F.chordBit d i = true
    · exact .inr (not_or.mp (fun e => hs ⟨he,e⟩))
    · exact .inl (Bool.eq_false_iff.mpr he)
  have hr : F.B.Rule (v.label F.B) t i k :=
    rule hv ht hk (h.ring_cover hi hk hc)
  have hl : tick k 11 (F.chordBit d i) = 0 ∧ tick k 17 (F.chordBit d i) = 0 := by
    rcases hc with hc|hc
    · simp [tick,hc]
    · simp [tick,hc.1,hc.2]
  rw [hl.1,hl.2,Nat.add_zero]
  by_cases hz : k = 0
  · subst k
    rw [Board.Rule,Board.gap_zero hv.free.mem ht] at hr
    have hw : tick 0 j (inside j) = 0 := by
      by_cases hj : j = 0
      · simp [tick,inside,hj]
      · simp [tick,Ne.symm hj]
    rw [hw,Nat.add_zero]
    cases he : t.link i
    · rw [hr.2 (by simp [he])]
      cases t.bit i (F.B.prev i 0) <;> rfl
    · rw [(hr.1 he).1,(hr.1 he).2]; rfl
  rw [Board.Rule,Board.child_gap hv.free hi _ (Nat.pos_of_ne_zero hz) hk] at hr
  change (k = j → _) ∧ (¬ k = j → _) at hr
  by_cases he : k = j
  · subst k
    rw [(hr.1 rfl).1,(hr.1 rfl).2]
    simp [tick,inside,hz]
  · rw [hr.2 he]
    simp only [tick,ite_eq_right he,ite_eq_right hz,Nat.add_zero]
    cases t.bit i (F.B.prev i k) <;> rfl

theorem child (hv : F.Hole a v) {i : ℕ} (hi : i ∈ F.B.children) :
    ((F.B.read d).link i = true ↔ v.atRing i ≠ 0) ∧
    if v.atRing i = 0 then F.chordBit d i = false ∧
        ∀ k < F.B.size i, (F.B.read d).bit i k = Ring.alt ((F.B.read d).bit i 0) k
      else ChordParity.Exit (F.B.size i) 11 17 (v.atRing i) (F.chordBit d i) ((F.B.read d).bit i) := by
  have hs : ChordParity.Layout (F.B.size i) 11 17 :=
    ⟨F.B.even _ (F.B.child hi),rfl,rfl,by decide,F.lt17 hi⟩
  obtain ⟨hl,hb⟩ := (ring_iff hs (hv.free.bound (F.B.child hi))
    (hv.tips hi).1 (hv.tips hi).2).mp (h.counts hv hi)
  exact ⟨by rw [hl,inside,decide_eq_true_eq],hb⟩

theorem root (hv : F.Hole a v) : F.B.Phase v (F.B.read d) 0 := by
  apply (Board.classify hv.free.mem F.B.root (hv.free.bound F.B.root)
    (Board.root_gap hv.free (fun _ hi => (h.child hv hi).1))).mp
  exact fun k hk => rule hv F.B.root hk (h.plain (F.B.pos_mem F.B.root hk) (F.root_clear hk))

theorem no_extra (hv : F.Hole a v) (hr : v.ring = 0) :
    ∀ i ∈ F.B.children, F.chordBit d i = false := by
  intro i hi
  have hx := (h.child hv hi).2
  rw [ite_eq_left (by simp [Move.atRing,hr,F.B.child_ne hi] : v.atRing i = 0)] at hx
  exact hx.1

end Matching
end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.Matching.child
#print axioms SmithOdd.Short.Geometry.Frame.Matching.root
