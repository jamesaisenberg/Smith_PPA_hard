import SocketColors
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
variable {M : Networks} {z : Known} {u t f g q : Color ℕ} {a : ℕ} {v : Move}
variable {F : Frame}

theorem Frame.Access.program_aux {p : Palette}
    {P : Color ℕ → Color ℕ → Prop} {n : ℕ} (hn : F.endSlot = n+1)
    (h : ∀ f g g', (∀ i ≤ n, g i = g' i) → (P f g ↔ P f g'))
    (ha : F.Access t f g p) (hw : P f g) :
    P (t ∘ contact) (t ∘ F.B.pos 0) := by
  rw [ha.1]
  exact (h f _ g (fun k hk => ha.2.1 k (by omega))).mpr hw

theorem put_general {p : Palette} {P : Color ℕ → Color ℕ → Prop} {m : ℕ} {W : Pairing.Wiring}
    (hf : F.endSlot = 2*m+1) (hm : F.B.size 0 = T m) (ha : a = 1 → position v = F.B.size 0)
    (hc : ∀ f g g', (∀ i ≤ 2*m, g i = g' i) → (P f g ↔ P f g'))
    (hw : ∀ t, Respects W t ↔ t 0 = t 1 ∧ t F.last = t (contact 0) ∧ P (t ∘ contact) (t ∘ F.B.pos 0))
    (hv : F.Hole a v) (hr : v.ring = 0) (hu : ∀ i ≤ T m, F.path u i = q i) (hp : P f g)
    (hrout : Routed m (position v) (decide (a = 1)) (f 0) g q) :
    ∃ t, F.Attached a u t ∧ F.Access t f g p ∧ Respects W t := by
  obtain ⟨t,hat,hb,h0,he⟩ := hv.put_root_aux (p := p) hr hm ha hu hrout
  exact ⟨t,hat,hb,(hw t).mpr ⟨h0,he,hb.program_aux hf hc hp⟩⟩

attribute [local irreducible] program
set_option maxHeartbeats 30000 in
theorem put_root {p : Palette} (hv : (frame M z).Hole a v) (hr : v.ring = 0)
    (hu : ∀ i ≤ T (L M z), (frame M z).path u i = q i)
    (hp : program M z f g)
    (hrout : Routed (L M z) (position v) (decide (a = 1)) (f 0) g q) :
    ∃ t, (frame M z).Attached a u t ∧ (frame M z).Access t f g p ∧ Respects (loom M z) t := by
  exact put_general (F := frame M z) (p := p) (q := q) (u := u) (m := L M z) (f := f) (g := g) (W := loom M z) (a := a) (v := v) (P := program M z) (end_slot M z) (show (frame M z).B.size 0 = T (L M z) from rfl) (far M z hv hr)
    (fun f i j => program_congr M z f (g := i) (g' := j)) (loom_iff M z) hv hr hu hp hrout
end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.put_root
