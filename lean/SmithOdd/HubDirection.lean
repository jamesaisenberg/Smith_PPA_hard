module
public import SmithOdd.HubCross

/-! The bypass at the marked step reverses the order of exactly the
preceding blocks. The internal paths of all other blocks may vary. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function Tape

variable {n a e i j k x u : ℕ} {W V U Z : Wiring} {s : Bank} {D : ℕ → Prop}
    {B : Address} {d : Bank} {g : Color ℕ} {q : Bool}

def skipped (B : Address) (i z : ℕ) := if z = (B i).2 then 1 else z

def portion (B : Address) (i j : ℕ) (g : Color ℕ) (z : ℕ) :=
  if (B j).2 ≤ z ∧ ((B i).2 < (B j).2 ∨ z < (B i).2) then g (B j).2 else g 1

def along (B : Address) (i j : ℕ) (g : Color ℕ) (z : ℕ) :=
  g (skipped B i z) = portion B i j g z

variable (l : Line n D B d) (hi : D i) (hj : D j)
  (h1 : g 1 = g 2)
  (he : ∀ k, D k → k ≠ i → k ≠ j → g (B k).2 = g (redirect B i (B k).1))

include l hi hj h1 he

theorem along_end (hk : D k) : along B i j g (B k).2 := by
  induction k using WellFounded.induction (measure fun k => (B k).2).wf with
  | h k ih =>
    have hsi := l.span i hi
    have hsj := l.span j hj
    have hsk := l.span k hk
    by_cases hki : k = i
    · subst k
      simp [along,skipped,portion]
    have hki' := l.apart k i hk hi hki
    by_cases hkj : k = j
    · subst k
      unfold along skipped portion
      split_ifs <;> first | rfl | omega
    have hkj' := l.apart k j hk hj hkj
    have ha : along B i j g (B k).1 := by
      rcases l.left k hk with hb|⟨t,ht,ht'⟩
      · rw [hb]
        simp [along,skipped,portion,show 2 ≠ (B i).2 by omega,
          show ¬ (B j).2 ≤ 2 by omega,h1]
      · rw [← ht']
        exact ih t (show (B t).2 < (B k).2 from ht'.trans_lt hsk.2.1) ht
    have hd : redirect B i (B k).1 = skipped B i (B k).1 := by
      simp [redirect,detour,skipped,show (B k).1 ≠ (B i).1 by omega]
    unfold along at ha ⊢
    have hsk' : skipped B i (B k).2 = (B k).2 := ite_eq_right (by omega)
    rw [hsk',he k hk hki hkj,hd,ha]
    unfold portion
    split_ifs <;> first | rfl | omega

theorem along_start (hk : D k) : along B i j g (B k).1 := by
  rcases l.left k hk with hb|⟨t,ht,ht'⟩
  · have hsi := l.span i hi
    have hsj := l.span j hj
    rw [hb]
    simp [along,skipped,portion,show 2 ≠ (B i).2 by omega,show ¬ (B j).2 ≤ 2 by omega,h1]
  · rw [← ht']
    exact along_end l hi hj h1 he ht

theorem along_last : g (redirect B i (n-2)) = portion B i j g (n-2) := by
  have hsi := l.span i hi
  have hsj := l.span j hj
  have hh : redirect B i (n-2) = skipped B i (n-2) := by
    simp [redirect,detour,skipped,show n-2 ≠ (B i).1 by omega]
  rw [hh]
  rcases l.last with h2|⟨t,ht,ht'⟩
  · omega
  · rw [← ht']
    exact along_end l hi hj h1 he ht

theorem orientation (h0 : g (redirect B i (n-2)) = g 0) (ht : g (B i).1 = g (B i).2) :
    if j = i then g (B i).2 = g 0
    else if (B j).2 ≤ (B i).1 then
      g (redirect B i (B j).1) = g 0 ∧ g (B j).2 = g (B i).2
    else
      g (redirect B i (B j).1) = g (B i).2 ∧ g (B j).2 = g 0 := by
  have hi' := along_start l hi hj h1 he hi
  have hj' := along_start l hi hj h1 he hj
  have hz := h0.symm.trans (along_last l hi hj h1 he)
  have hsi := l.span i hi
  have hsj := l.span j hj
  rw [along,skipped,ite_eq_right (by omega : (B i).1 ≠ (B i).2),ht] at hi'
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl,hi',hz]
    simp [portion,show ¬ (B i).2 ≤ (B i).1 by omega,show ¬n-2 < (B i).2 by omega]
  have hji' := l.apart j i hj hi hji
  have hh : redirect B i (B j).1 = skipped B i (B j).1 := by
    simp [redirect,detour,skipped,show (B j).1 ≠ (B i).1 by omega]
  rw [ite_eq_right hji,hh,hj',hi',hz]
  unfold portion
  split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega

end SmithOdd.Pairing.Schedule
