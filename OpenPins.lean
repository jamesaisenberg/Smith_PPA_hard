module

public import DataOpen

@[expose] public section

/-! Expose precisely the colors of the active ring. Its six control
contacts are either fixed or split between the two sides of X. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape
variable {M : Networks} {z : Known} {i n : ℕ} {w h C v f d g : Color ℕ}
  {s : Schedule.Bank} {F D : ℕ → Color ℕ} {b : ℕ → Bool}

def exposed (w : Color ℕ) (k : ℕ) := if k < 14 then w (Fast.port k) else w (32+(k-14))

theorem exposed_eq (a t x : Bool) (w : Color ℕ) (k : ℕ) (hk : k < 14+6*n) :
    exposed w k = w ((screen n a t x).port k) := by
  rw [screen_ports _ _ _ _ _ hk,exposed]; split <;> rfl

theorem exposed_send (n : ℕ) (w : Color ℕ) :
    send (exposed w) 14 n = send w 32 n := by
  simp only [send,List.range'_eq_map_range,List.map_map]
  apply List.map_congr_left
  intro k _
  simp [Function.comp,exposed]

theorem fixed_control (hi : i ∈ ids M z) (hy : i ≠ y M z)
    (hw : Exterior M z i (assignment M z b) w) :
    Respects (signal 7 (fixedBit M z i)) (exposed w) := by
  have hc : control M z i (assignment M z b) = fixedBit M z i := by
    rw [control,((resolved M z hi).2.2.2.2).resolve_left hy]
    simp [Block.read,assignment]
  have hh := (show Face _ _ _ _ from hw).last
  have he := (show Face _ _ _ _ from hw).end_eq
  rw [hc,signal_iff] at hh
  rw [signal_iff]
  have h7 : exposed w 7 = w 25 := he
  rw [h7]
  exact hh

theorem shared_control (hf : Pieces M z i C w F f) (hd : Pieces M z i C w D d)
    (hp : ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C v w h j (F j) (D j))
    (hy : i = y M z) : Side f d (exposed w) := by
  have hx := (x_slot M z).1
  have hn : 0 ≠ owner M z i := by rw [hy,first_y]; decide
  have hs := (hp 0 hx hn).side hy rfl
  have hl := (Slots.positions M z).2.1
  have ht (k : ℕ) (h1 : 28 < k) (h2 : k ≤ 52) :
      f k = F 0 k ∧ d k = D 0 k :=
    ⟨hf.rest 0 hx hn _ (by omega) (by omega),hd.rest 0 hx hn _ (by omega) (by omega)⟩
  unfold Side
  rw [(ht 30 (by decide) (by decide)).1,(ht 30 (by decide) (by decide)).2,
      (ht 32 (by decide) (by decide)).1,(ht 32 (by decide) (by decide)).2,
      (ht 34 (by decide) (by decide)).1,(ht 34 (by decide) (by decide)).2]
  exact ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2.1.symm,hs.2.2.2.2.1.symm,
    hs.2.2.2.2.2.symm⟩

theorem target_pins (hw : Exterior M z i v w) (hd : Pieces M z i C w D d) :
    targetPins (decide (i = y M z)) (exposed w) = (six (offset M z i+19) false true).map d := by
  let a := offset M z i
  change _ = [d (a+19),d (a+22),d (a+23),d (a+20),d (a+21),d (a+24)]
  have hh (k) (h1 : 0 < k) (h2 : k < 24) : d (a+k) = w k :=
    (hd.main _ h1 h2.le).trans (ite_eq_right h2.ne)
  have ht : d (a+24) = returnBit M z i w :=
    (hd.main _ (by decide) le_rfl).trans (ite_eq_left rfl)
  rw [hh 19 (by decide) (by decide),hh 22 (by decide) (by decide),
    hh 23 (by decide) (by decide),hh 20 (by decide) (by decide),
    hh 21 (by decide) (by decide),ht]
  by_cases hy : i = y M z
  · rw [returnBit,ite_eq_left hy,decide_eq_true hy,← (show Face _ _ _ _ from hw).end_eq]; rfl
  rw [returnBit,ite_eq_right hy,decide_eq_false hy]; rfl

theorem exposed_bundle (hi : i ∈ ids M z) (hw : Exterior M z i (assignment M z b) w)
    (hf : Pieces M z i C w F f) (hd : Pieces M z i C w D d)
    (hp : ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C (assignment M z b) w h j (F j) (D j))
    (hg : g (mark M z i) = w 5)
    (hh : stream (offset M z i) d (others M z i) = send w 32 (6*(others M z i).length)) :
    bundle M z i f d g (exposed w) := by
  refine ⟨hg,⟨?_,target_pins hw hd⟩,(exposed_send _ _).trans hh.symm⟩
  split
  · rename_i hy; exact shared_control hf hd hp (of_decide_eq_true hy)
  · rename_i hy; exact fixed_control hi (fun h => hy (decide_eq_true h)) hw

end SmithOdd.Short.Geometry
