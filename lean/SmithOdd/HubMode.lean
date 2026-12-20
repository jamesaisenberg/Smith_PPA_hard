module
public import SmithOdd.HubAcceptance
public import SmithOdd.Suppress

/-! Ring by ring, physical edges can be exchanged for a passive endpoint
row or the active exit row. The agreement relation keeps the two colors
on opposite sides of a missing leg independent. -/
@[expose] public section

namespace SmithOdd.Hub.Mode
open SmithOdd.Ring

def rowAt (n j : ℕ) (b : Bool) : HasWire :=
  if j = 0 then row n (if b then 0 else n) else exitRow n j

def OnRing (n j : ℕ) (b : Bool) (g : ℕ → Bool) :=
  ∀ k, k < n → Move.bits j b k = false → g k = g (if k+1 = n then 0 else k+1)

def Fits (n j : ℕ) (f g : ℕ → Bool) :=
  (j ≠ 0 → f 0 = f j) ∧ ∀ k, k < n → ¬(j ≠ 0 ∧ (k = 0 ∨ k = j)) → g k = f k

variable {n j : ℕ} {b : Bool} {f g : ℕ → Bool}

theorem passive_iff (hn : 6 ≤ n) (he : n%2 = 0) :
    OnRing n 0 b f ↔ Uniform n id (rowAt n 0 b) f := by
  unfold OnRing Uniform rowAt Move.bits row alt
  cases b <;> simp only [id_eq,ite_true,Bool.false_eq_true,ite_false,
    Bool.not_false,Bool.not_true]
  · have h0 : n ≠ 0 := by omega
    simp only [ite_eq_right h0]
    constructor
    · rintro h u v _ hv ⟨hu,rfl,_⟩
      simpa [show u+1 ≠ n by omega] using h u (by omega) (by simp [hu])
    · intro h k hk hb
      split at hb
      · simpa [show k+1 ≠ n by omega] using h k (k+1) (by omega) (by omega)
          ⟨by assumption,rfl,by omega⟩
      · contradiction
  · constructor
    · rintro h u v _ hv (⟨rfl,rfl⟩|⟨hu,rfl,_⟩)
      · simpa [show n-1+1=n by omega] using (h (n-1) (by omega)
          (by simp [show (n-1)%2 ≠ 0 by omega])).symm
      · simpa [show u+1 ≠ n by omega] using h u (by omega) (by simp [hu])
    · intro h k hk hb
      split at hb
      · contradiction
      · split
        · rename_i hlast
          have heq : k = n-1 := by omega
          subst k
          exact (h _ _ (by omega : 0 < n-1) (by omega) (.inl ⟨rfl,rfl⟩)).symm
        · exact h _ _ (by omega) (by omega) (.inr ⟨by omega,rfl,by omega⟩)

theorem active_iff (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n) :
    OnRing n j b g ↔ Kept n j g := by
  have hne : j ≠ 0 := by omega
  simp only [OnRing,Move.bits,ite_eq_right hne]
  constructor
  · intro h
    refine ⟨?_,fun i hi hf => ?_⟩
    · simpa only [ite_eq_left (show n-1+1 = n by omega)] using
        h (n-1) (by omega) (forced_incident he hj hl).2.2.2
    · simpa [show i+1 ≠ n by omega] using h i (by omega) hf
  · intro h k hk hf
    split
    · rw [show k = n-1 by omega]
      exact h.1
    · exact h.2 _ (by omega) hf

theorem physical_iff (hn : 6 ≤ n) (he : n%2 = 0) (hj : j = 0 ∨ j%2 = 1) (hl : j < n) :
    Uniform n id (rowAt n j b) f ↔ ∃ g, OnRing n j b g ∧ Fits n j f g := by
  rcases hj with rfl|hj
  · constructor
    · exact fun h => ⟨f,(passive_iff hn he).mpr h,fun _ => rfl,fun _ _ _ => rfl⟩
    · rintro ⟨g,hg,_,h⟩ u v hu hv hw
      rw [id_eq,id_eq,← h _ (by omega : u < n) (by simp),← h v hv (by simp)]
      exact (passive_iff hn he).mp hg u v hu hv hw
  · have hne : j ≠ 0 := by omega
    rw [rowAt,ite_eq_right hne,Ring.physical_iff hn he hj hl]
    constructor
    · rintro ⟨heq,g,hg,ha⟩
      exact ⟨g,(active_iff he hj hl).mpr hg,fun _ => heq,
        fun k hk h => ha k hk (by tauto) (by tauto)⟩
    · rintro ⟨g,hg,hh,ha⟩
      exact ⟨hh hne,g,(active_iff he hj hl).mp hg,fun k hk h0 hj => ha k hk (by tauto)⟩

theorem anchored (hn : 6 ≤ n) (he : n%2 = 0) (hj : j = 0 ∨ j%2 = 1) (hl : j < n)
    {c : Bool} (h : OnRing n j b g) (ha : Fits n j f g) (hc : ∀ k, k < n → f k = c)
    (k : ℕ) (hk : k < n) : g k = c := by
  rcases hj with rfl|hj
  · exact (ha.2 _ hk (by simp)).trans (hc _ hk)
  · have hg := (active_iff he hj hl).mp h
    apply Ring.anchored (V := Unit) (loc := fun _ => ()) (f := fun _ => c)
      hn he hj hl (fun _ _ => rfl) hg _ k hk ()
    intro i hi h0 hj
    exact (ha.2 i hi (by tauto)).trans (hc _ hi)

end SmithOdd.Hub.Mode
