module

public import ViewCover

@[expose] public section

/-! Both directions of the center command expose the same third
matching. In the ordinary case contact 24 takes the onward color 31. -/
namespace SmithOdd.Short.Geometry
open Network Undirected Pairing Pairing.Schedule Steps Short.Tape
open _root_.SmithOdd.Tape (crossed)

def crossLocal (r : Bool) (w : Color ℕ) (b : Bool) (k : ℕ) :=
  if k = 0 then w (leg r)
  else if k = leg r then w 5 else if k = 24 ∨ k = 25 then b else w k

theorem center_color (r : Bool) (w : Color ℕ) (b : Bool) (h : Respects middleRow w) :
    Respects (side Fast.routes r) (crossLocal r w b) := by
  have hl : side Fast.routes false = [(0,3),(16,20),(9,17),(10,1),(2,11),(8,21),
      (22,13),(14,23),(12,15),(4,5),(6,7),(18,19),(24,25)] := by decide +kernel
  have hr : side Fast.routes true = [(0,4),(9,17),(20,16),(5,3),(10,1),(2,11),
      (8,21),(22,13),(14,23),(12,15),(6,7),(18,19),(24,25)] := by decide +kernel
  have hn (f : Color ℕ) : Respects [] f := by simp [Respects]
  simp only [middleRow,respects_cons,hn] at h
  cases r <;> simp [hl,hr,respects_cons,hn,crossLocal,leg] <;> grind

variable {M : Networks} {z : Known} {i j : ℕ} {w h C v f : Color ℕ}
  {s : Schedule.Bank} {r : Bool} {F : ℕ → Color ℕ}

theorem leg_bounds (r : Bool) : 0 < leg r ∧ leg r < 24 := by cases r <;> decide
def crossedRow (M : Networks) (z : Known) (i : ℕ) (f w : Color ℕ) :=
  crossed 0 (hit M z i) f (w 5)

theorem main_store (hi : i ∈ ids M z) (hs : Snapshot M z i s r)
    (hf : Pieces M z i C w F f) (hr : Respects middleRow w) :
    Respects (s (owner M z i))
      (pull (redirect (Slots.address M z) (owner M z i) (offset M z i))
        (crossedRow M z i f w)) := by
  let a := offset M z i
  have hb := leg_bounds r
  have hz : redirect (Slots.address M z) (owner M z i) a = 0 := by
    change detour a (a+26) true a = 0
    simp [detour]
  rw [hs.main,Slots.place,_root_.SmithOdd.Tape.rename_respects,hz]
  apply (Pairing.respects_congr (g := crossLocal r w (returnBit M z i w)) _).mpr
    (center_color r w _ hr)
  intro k hk
  have hk' : k < 26 := (Slots.local_matches (some r)).mem.mp hk
  change crossed 0 (hit M z i) f (w 5) (localName 0 (SelectorBlock.Interval.shift a k)) = _
  have hp : hit M z i = a + leg r := hs.pivot
  have hpad : f (a+25) = returnBit M z i w := by
    rw [show f (a+25) = rim M z i C w (a+26) from hf.pad _ (owner_domain M z hi)]
    exact ite_eq_left (.inr rfl)
  by_cases hk0 : k = 0
  · subst k
    have hl : f (a+leg r) = w (leg r) :=
      (hf.main _ hb.1 hb.2.le).trans (ite_eq_right hb.2.ne)
    simp [crossed,hp,SelectorBlock.Interval.shift,localName,crossLocal,hl]
  have hn : a + k ≠ 0 := by omega
  simp only [SelectorBlock.Interval.shift,ite_eq_right hk0,localName,ite_eq_right hn,crossed,
    Function.update_of_ne hn,hp,crossLocal]
  by_cases he : k = leg r
  · subst k
    simp
  rw [Function.update_of_ne (show a+k ≠ a+leg r by omega),ite_eq_right he]
  by_cases hk25 : k = 25
  · subst k; simp [hpad]
  rw [show f (a+k) = body M z i w k from hf.main _ (by omega) (by omega)]
  simp [body,hk25]

theorem auxiliary_rim (hi : i ∈ ids M z) (he : Edges M z i h C w)
    (hj : j ∈ keys M z) (hne : j ≠ owner M z i) :
    rim M z i C w (Slots.right M z j) = C (Slots.right M z j) := by
  have hsep := Slots.separated M z hne hj (owner_domain M z hi)
  change Slots.right M z j ≤ offset M z i ∨ offset M z i + 26 ≤ Slots.left M z j at hsep
  have hne' : Slots.right M z j ≠ offset M z i+26 := by unfold Slots.right at *; omega
  unfold rim
  split
  · rename_i hh
    have hx := hh.resolve_right hne'
    have hy : i ≠ y M z := by
      rintro rfl
      rw [(y_slot M z).1] at hx
      unfold Slots.right at hx
      omega
    rw [hx,he.begin,returnBit,ite_eq_right hy]
  · rfl

end SmithOdd.Short.Geometry
