import PassiveTest
/-! At the center of an active ring, the wire side of the marker is
independent of its path side. The gap on the path sees the pivot, while
the actual program socket still has the color of pin 1. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
variable {F : Frame} {a i k m : ℕ} {u f g q : Color ℕ} {v : Move}

def Punctured (m i : ℕ) (g : Color ℕ) :=
  ∃ k < m, i = 2*k+1 ∧ g (2*k) = g (2*k+2) ∧ Rest m k g

theorem Punctured.route (h : Punctured m i g) (f : Color ℕ) :
    ∃ q : Color ℕ, q 0 = f 0 ∧ q (T m) = f 0 ∧
    (∀ j ≤ 2*m, j ≠ i → g j = q (j+1)) ∧
    ∀ j < T m, omitEdge (i+1) j = false → q j = q (j+1) := by
  obtain ⟨k,hk,rfl,hg,hL,hR⟩ := h
  let g' : Color ℕ := fun j => if j = 2*k+1 then f 0 else g j
  have hh : OddPath.Hole 0 m k f g' := by
    refine ⟨by simp [g'],?_,?_,?_⟩
    · simp [g',hg]
    · intro j hj
      simp [g',show 2*j ≠ 2*k+1 by omega,show j ≠ k by omega,hL _ hj]
    · intro j hj hl
      simp [g',show j ≠ k by omega,show 2*j+2 ≠ 2*k+1 by omega,hR _ hj hl]
  obtain ⟨q,hq⟩ := (OddPath.lift_middle hk f g').mp hh
  obtain ⟨h0,ht,he,_⟩ := (route_iff (by unfold T; omega) _).mp hq
  refine ⟨q,h0,ht,?_,hq.2.2.2⟩
  intro j hj hn
  simpa only [g',ite_eq_right hn,ite_eq_right (by omega : j+1 ≠ 2*k+2)] using he j hj

theorem Frame.Hole.paint_active {p : Palette}
    (hv : F.Hole a v) (hn : v.ring ≠ 0) (hm : F.B.size 0 = T m)
    (hu : ∀ i ≤ T m, F.path u i = q i)
    (hs : q 0 = f 0) (he : q (T m) = f 0)
    (hg : ∀ j ≤ 2*m, j ≠ v.ring → g j = q (j+1)) :
    ∃ t, F.Attached a u t ∧ F.Access t f g p ∧ t 0 = t 1 ∧ t F.last = t (contact 0) := by
  obtain ⟨t,hat,hac⟩ := F.paint a u f g p (by
    intro i hi hx
    rw [hv.private_socket hn (hi.trans F.end_lt)]
    unfold endSlot at hi
    rw [hm,T] at hi
    have hn' : i ≠ v.ring := fun eq => hx (eq.symm ▸ (F.B.mem_rings.mp hv.free.1).resolve_left hn)
    exact (hu (i+1) (by unfold T; omega)).trans (hg i (by omega) hn').symm)
  have ha : 1 ≠ a := by
    rw [hv.active_port hn]
    exact fun h => F.one_out (h.symm ▸ F.B.pos_mem hv.free.1 hv.free.2.1)
  have h1 := hat 1 ((F.mem_ends _).mpr (.inl rfl))
  rw [Frame.redirect,ite_eq_right ha,Frame.atCore,ite_eq_left rfl] at h1
  have h2 := hat F.last ((F.mem_ends _).mpr (.inr (.inr ⟨F.last_free,F.root_clear F.end_lt⟩)))
  rw [last,hv.private_socket hn F.end_lt] at h2
  have hl : u F.last = f 0 := by
    rw [← F.path_end u,hm,hu _ le_rfl,he]
  have h0 : t (contact 0) = f 0 := congrFun hac.1 0
  exact ⟨_,hat,hac,(hv.atStart hat).trans ((hu 0 (Nat.zero_le _)).trans
    (hs.trans (h1.trans hl).symm)),h2.trans (hl.trans h0.symm)⟩

variable {M : Networks} {z : Known}
attribute [local irreducible] program Slots.commands Slots.input Slots.data
theorem put_active {p : Palette} (hv : (frame M z).Hole a v) (hn : v.ring ≠ 0)
    (hu : ∀ i ≤ T (L M z), (frame M z).path u i = q i)
    (hs : q 0 = f 0) (he : q (T (L M z)) = f 0)
    (hg : ∀ j ≤ 2*L M z, j ≠ v.ring → g j = q (j+1))
    (hp : program M z f g) :
    ∃ t, (frame M z).Attached a u t ∧ (frame M z).Access t f g p ∧ Respects (loom M z) t := by
  obtain ⟨t,ha,hb,h0,h1⟩ := hv.paint_active (p := p) (m := L M z) hn rfl hu hs he hg
  have hx := hb.program_aux (P := program M z) (end_slot M z)
    (fun f i j => program_congr M z f (g := i) (g' := j)) hp
  exact ⟨t,ha,hb,(loom_iff M z t).mpr ⟨h0,h1,hx⟩⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.Punctured.route
#print axioms SmithOdd.Short.Geometry.put_active
