module

public import ProgramLocal

@[expose] public section

/-! Reassemble the program-side matching at the gap. -/
namespace SmithOdd.Short.Geometry
open Network Undirected Pairing Pairing.Schedule Steps Short.Tape
open _root_.SmithOdd.Tape (crossed)
variable {M : Networks} {z : Known} {i j k : ℕ} {w h C v f : Color ℕ}
  {s : Schedule.Bank} {r : Bool} {F D : ℕ → Color ℕ}

theorem not_hit (hs : Snapshot M z i s r) (w f : Color ℕ)
    (hk : k ≠ 0) (hu : k ≤ offset M z i ∨ offset M z i+26 ≤ k) :
    crossedRow M z i f w k = f k := by
  have := leg_bounds r
  rw [crossedRow,crossed,Function.update_of_ne hk,hs.pivot,Function.update_of_ne (by omega)]

theorem redirect_color (hs : Snapshot M z i s r) (he : Edges M z i h C w)
    (hf : Pieces M z i C w F f) (hk : 1 < k) (hu : k < offset M z i ∨ offset M z i+26 ≤ k)
    (hr : f k = rim M z i C w k) :
    crossedRow M z i f w (redirect (Slots.address M z) (owner M z i) k) = enterColor M z i C w k := by
  have ha : 1 < offset M z i := Slots.left_pos ..
  change crossedRow _ _ _ _ _ (detour (offset M z i) (offset M z i+26) true k) = _
  have heq : i = y M z → offset M z i = 2 := by rintro rfl; exact (y_slot M z).1
  unfold detour enterColor
  by_cases hx : k = offset M z i+26
  · rw [ite_eq_left hx,not_hit hs w f (by decide) (.inl ha.le),hf.one,hx]
    by_cases hy : i = y M z
    · simp [rim,returnBit,hy,(y_slot M z).1]
    rw [he.turn,ite_eq_right (fun h => hy h.1)]
    unfold rim
    split
    · rename_i h2
      have hh := h2.resolve_right (by omega)
      rw [returnBit,ite_eq_right hy,hh,he.begin]
    · rfl
  rw [ite_eq_right hx,ite_eq_right (fun h => (show k ≠ offset M z i by omega) h.1),
      not_hit hs w f (by omega) (by omega),hr]
  have hn : ¬(i = y M z ∧ k = 28) := fun h => hx (by have := heq h.1; omega)
  simp [rim,hn,hx,show k ≠ offset M z i by omega]

theorem other_store (hi : i ∈ ids M z) (hs : Snapshot M z i s r) (he : Edges M z i h C w)
    (hf : Pieces M z i C w F f) (hj : j ∈ keys M z) (hne : j ≠ owner M z i)
    (hp : Sector M z i s C v w h j (F j) (D j)) :
    Respects (s j) (pull (redirect (Slots.address M z) (owner M z i) (Slots.left M z j))
      (crossedRow M z i f w)) := by
  obtain ⟨m,hm,hr⟩ := hp.word
  rw [hm,Slots.place,_root_.SmithOdd.Tape.rename_respects]
  apply (Pairing.respects_congr _).mpr hr
  intro k hk
  have hl := (Slots.local_matches m).mem.mp hk
  have hsep := Slots.separated M z hne hj (owner_domain M z hi)
  change Slots.left M z j + 26 ≤ offset M z i ∨ offset M z i + 26 ≤ Slots.left M z j at hsep
  by_cases hz : k = 0
  · subst k
    exact redirect_color hs he hf (Slots.left_pos ..) (by omega) (hf.left _ hj)
  have hn : Slots.left M z j + k ≠ 0 := by omega
  simp only [pull,Function.comp_apply,SelectorBlock.Interval.shift,localName,draw,ite_eq_right hz,
    ite_eq_right hn]
  rw [not_hit hs w f hn (by omega)]
  by_cases hx : k = 25
  · subst k
    rw [hf.pad _ hj,auxiliary_rim hi he hj hne,ite_eq_left rfl]
  rw [ite_eq_right hx,hf.rest _ hj hne _ (by omega) (by omega)]

theorem program_open (hi : i ∈ ids M z) (hs : Snapshot M z i s r) (he : Edges M z i h C w)
    (hw : Exterior M z i v w) (hf : Pieces M z i C w F f)
    (hp : ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C v w h j (F j) (D j)) :
    ∃ g, program M z f g ∧ Punctured (L M z) (mark M z i) g ∧ g (mark M z i) = w 5 := by
  apply cross_program M z hi
  apply by_view (Slots.line M z v) (owner_domain M z hi) hs.view hs.tie
  · have ha : 1 < offset M z i := Slots.left_pos ..
    change crossedRow M z i f w (offset M z i) = crossedRow M z i f w (offset M z i+26)
    rw [not_hit hs _ _ (by omega) (.inl le_rfl),not_hit hs _ _ (by omega) (.inr le_rfl)]
    have hj := owner_domain M z hi
    exact (hf.left _ hj).trans ((ite_eq_left (.inl rfl) : rim M z i C w (offset M z i) =
      returnBit M z i w).trans (((hf.right _ hj).trans (ite_eq_left (.inr rfl))).symm))
  · have hb := span_big M z
    have ha : offset M z i+26 ≤ Slots.span M z-2 := Slots.right_bound (owner_domain M z hi)
    exact (redirect_color hs he hf (by omega) (.inr ha) hf.endAt).trans
      ((ite_eq_right (by omega : ¬(i = y M z ∧ Slots.span M z-2 = 28))).trans
        (he.finish.trans ((not_hit hs w f (by omega) (by omega : Slots.span M z-1 ≤ offset M z i ∨
          offset M z i+26 ≤ Slots.span M z-1)).trans hf.last).symm))
  intro j hj
  by_cases hn : j = owner M z i
  · subst j; exact main_store hi hs hf (show Face _ _ _ _ from hw).row
  exact other_store hi hs he hf hj hn (hp _ hj hn)
end SmithOdd.Short.Geometry
