import Bridges
/-! Both directions of the passive comparison, including all junction
colors and the boundary case where the two ends at the right coincide. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
variable {M : Networks} {z : Known} {D : Pairing.Wiring} {a : ℕ} {v : Move}
  {b : ℕ → Bool} {u t : Color ℕ}

theorem extends_uniform (hc : (ends D).Perm (junctions M z))
    (hat : (frame M z).Attached a u t) (hU : Within (frame M z).core.vertices u (u 0))
    (hf : ∀ i < Slots.span M z, t (contact i) = u 0)
    (hg : ∀ i ∈ markers M z, t ((board M z).pos 0 i) = u 0)
    (hh : Within (bankPins M z) t (u 0)) :
    Within (ends (skeleton M z ++ D)) t (u 0) := by
  have hj : Within (junctions M z) t (u 0) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hf i (List.mem_range.mp hi)
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hg i hi
    exact hh x hx
  intro x hx
  rw [ends_append,List.mem_append,(skeleton_ends M z).mem_iff,hc.mem_iff,List.mem_append] at hx
  rcases hx with (hx|hx)|hx
  · exact hj x hx
  · rw [hat x hx,Frame.redirect]
    split
    · rfl
    · exact hU _ ((frame M z).ends_core hx)
  exact hj x hx

theorem uniform_core
    (hq : ∀ i ≤ T (L M z), (frame M z).path u i = u 0)
    (hh : Within (bankPins M z) t (u 0))
    (hc : ∀ i ∈ markers M z, ∀ k < (board M z).size i, (frame M z).row u i k =
      Frame.realized (chain M z i).response (b i) (pinColors M z u t i) k) :
    Within (frame M z).core.vertices u (u 0) := by
  intro x hx
  rcases ((board M z).mem_core x).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
  · rfl
  rcases (board M z).mem_rings.mp hi with rfl|hc'
  · exact hq (k+1) hk
  change (frame M z).row u i k = u 0
  rw [hc i hc' k hk,Frame.realized,pinColors,feed]
  split
  · exact hq (i+1) ((board M z).bound _ hc')
  next hn =>
    have hb := (chain M z i).response.bound (b i) k (by rw [(chain_size M z hc').1]; exact hk)
    exact hh _ ((bank_mem M z _).mpr
      ⟨i,hc',_,positive_mem.mpr ⟨Nat.pos_of_ne_zero hn,hb⟩,rfl⟩)

attribute [local irreducible] Slots.commands Slots.input Slots.data

theorem from_path (h : Links M z D) (hv : (frame M z).Hole a v) (hr : v.ring = 0)
    (hd : v.Valid (board M z)) (hb : b 0 = true)
    (hp : Natural (Slots.span M z) (Slots.input M z) (Slots.commands M z) (Data M z b)
      (position v) (decide (a = 1))) :
    (frame M z).Test (skeleton M z ++ D) a (state ((frame M z).write a v b)).missing := by
  intro u t hu ht hat
  obtain ⟨hl,hc⟩ := (Frame.passive_iff a hd hr hb).mp hu
  obtain ⟨⟨hw,hi⟩,he⟩ := (whole_iff M z D t).mp ht
  have hx (i) (hm : i ∈ markers M z) :=
    (shrink hm hv (by rw [hr]; exact (board M z).child_ne hm) hat (b i)).mp
      ⟨hc i hm,hi i hm⟩
  have hg (i) (hm : i ∈ markers M z) :
      t ((board M z).pos 0 i) = (frame M z).row u 0 i := by
    have hh := resp_zero M z i (b i) (hx i hm).1
    exact (h.first t he i hm).trans hh.symm
  have ha : agrees M z b (t ∘ (board M z).pos 0) (palette t) := by
    intro i hm
    rw [Function.comp_apply,hg i hm]
    exact (hx i hm).1
  obtain ⟨hf,hs,hq⟩ := hp _ _ _ ((loom_iff M z t).mp hw).2.2
    (h.read b t he ha) (routed hv hr hat hg hl hw)
  have hs' (i) (hm : i ∈ markers M z) : t ((board M z).pos 0 i) = u 0 :=
    hs i (marker_lt hm)
  have hh := h.uniform b t (u 0) he ha hf hs'
  have hU := uniform_core (b := b) hq hh (fun i hi => (hx i hi).2)
  exact ⟨hU,extends_uniform h.ports hat hU hf hs' hh⟩

theorem passive_test (h : Links M z D) (hv : (frame M z).Hole a v)
    (hd : v.Valid (board M z)) (hr : v.ring = 0) (hb : b 0 = true) :
    (frame M z).Test (skeleton M z ++ D) a (state ((frame M z).write a v b)).missing ↔
      runPath M z a v b := by
  rw [root_natural M z hv hd hr]
  exact ⟨to_path h hv hr hd hb,from_path h hv hr hd hb⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.passive_test
