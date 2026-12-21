module

public import Paste

@[expose] public section
/-! A sufficient test on a row immediately after entry. Each stored
matching checks exactly its own block, with the left contact redirected.
The tie and finish pair account for the remaining two edges. -/
namespace SmithOdd.Short.Geometry
open Network Undirected Pairing Pairing.Schedule Steps Short.Tape

variable {n i : ℕ} {D : ℕ → Prop} {B : Address} {s d : Schedule.Bank} {W : Wiring}
    {f : Color ℕ}

theorem by_view (l : Line n D B d) (hi : D i) (hv : View n D B s W (redirect B i))
    (ht : partner (B i).1 W = (B i).2)
    (ha : f (B i).1 = f (B i).2) (hb : f (redirect B i (n-2)) = f (n-1))
    (hc : ∀ j, D j → Respects (s j) (pull (redirect B i (B j).1) f)) :
    Respects W f := by
  let ok := fun k => f k = f (partner k W)
  have hr (j : ℕ) (hj : D j) (k : ℕ) (hk : k ∈ ends (s j)) :
      ok (localName (redirect B i (B j).1) k) := by
    unfold ok
    rw [hv.store j hj _ hk]
    exact follow_color (hc j hj) k
  have h0 (j) (hj : D j) : ok (redirect B i (B j).1) :=
    hr j hj 0 (((hv.region j hj).span _).mpr (.inl rfl))
  have he : ok (redirect B i (n-2)) := by unfold ok; rw [hv.finish,hb]
  have edge (j) (hj : D j) : ok (redirect B i (B j).2) := by
    have hh := l.span j hj
    by_cases heq : (B j).2 = n-2
    · rw [heq]; exact he
    obtain ⟨k,hk,h1,h2⟩ := l.cover (B j).2 (by omega) (by omega)
    have hn : j ≠ k := by rintro rfl; omega
    have hx := l.apart j k hj hk hn
    have h3 := l.span k hk
    rw [show (B j).2 = (B k).1 by omega]
    exact h0 _ hk
  have ha' : ok (B i).1 := by unfold ok; rw [ht,ha]
  have hsp := l.span i hi
  have hsz := l.width
  have rev (k : ℕ) (hk : k < n) (h : ok k) : ok (partner k W) := by
    unfold ok; rw [partner_inv hv.cover.nodup (hv.cover.mem.mpr hk)]
    exact h.symm
  have all (k : ℕ) (hk : k < n) : ok k := by
    by_cases h : k = 0
    · rw [h]
      simpa [redirect,detour,show (B i).1 ≠ (B i).2 by omega] using h0 i hi
    by_cases h1 : k = 1
    · rw [h1]; simpa [redirect,detour] using edge i hi
    by_cases hn : k = n-1
    · rw [hn,←hv.finish]
      exact rev _ (by unfold redirect detour; split_ifs <;> omega) he
    by_cases hu : k = (B i).1
    · rw [hu]; exact ha'
    by_cases hx : k = (B i).2
    · rw [hx,←ht]; exact rev _ (by omega) ha'
    have hfix : redirect B i k = k := by simp [redirect,detour,hu,hx]
    by_cases hend : k = n-2
    · rw [←hfix,hend]; exact he
    obtain ⟨j,hj,h1,h2⟩ := l.cover k (by omega) (by omega)
    by_cases hj' : k = (B j).1
    · rw [←hfix,hj']; exact h0 _ hj
    have hu' := hr j hj k (((hv.region j hj).span k).mpr (.inr ⟨by omega,h2⟩))
    simpa [localName,h] using hu'
  rintro ⟨u,v⟩ huv
  exact (all u (hv.cover.mem.mp (endpoints (Or.inl huv)).1)).trans
    (congrArg f (partner_of_mem hv.cover.nodup (Or.inl huv)))

end SmithOdd.Short.Geometry
