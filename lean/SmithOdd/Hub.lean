module

public import SmithOdd.HubTour
public import SmithOdd.DoubleGraph

/-! A marked tour uses one hub spoke besides the mark. This determines
the entire wiring outside the core and leaves a matching on the core
with one exposed vertex. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity

/-- The hub is M.u. The core vertex M.v is joined to it by the mark.
Each element of ports is a subdivision vertex at one end of a paired
connection. Its neighbors are the hub, its mate and its attachment. -/
structure Layout where
  M : Double.Marked
  core : Finset ℕ
  ports : Finset ℕ
  mate : ℕ → ℕ
  attach : ℕ → ℕ
  start : M.v ∈ core
  hub_out : M.u ∉ core
  disjoint : ∀ a ∈ ports, a ∉ core
  declared : ∀ x ∈ core, x ∈ M.graph.vertices
  hub_neighbors : neighborhood M.graph M.u = insert M.v ports
  mate_mem : ∀ a ∈ ports, mate a ∈ ports
  mate_ne : ∀ a ∈ ports, mate a ≠ a
  mate_inv : ∀ a ∈ ports, mate (mate a) = a
  attach_mem : ∀ a ∈ ports, attach a ∈ core
  port_neighbors : ∀ a ∈ ports, neighborhood M.graph a = {M.u, mate a, attach a}
  core_degree : ∀ x ∈ core, (neighborhood M.graph x).card = 3
  vertices : ∀ x ∈ M.graph.vertices, x = M.u ∨ x ∈ ports ∨ x ∈ core

namespace Layout

variable (L : Layout)

theorem port_mem {a : ℕ} (ha : a ∈ L.ports) : a ∈ L.M.graph.vertices :=
  (mem_neighborhood.mp (show a ∈ neighborhood L.M.graph L.M.u by
    rw [L.hub_neighbors]; exact Finset.mem_insert_of_mem ha)).1

theorem port_ne_hub {a : ℕ} (ha : a ∈ L.ports) : a ≠ L.M.u :=
  (mem_neighborhood.mp (show a ∈ neighborhood L.M.graph L.M.u by
    rw [L.hub_neighbors]; exact Finset.mem_insert_of_mem ha)).2.ne.symm

theorem port_ne_start {a : ℕ} (ha : a ∈ L.ports) : a ≠ L.M.v :=
  fun he => L.disjoint a ha (he.symm ▸ L.start)

theorem port_degree {a : ℕ} (ha : a ∈ L.ports) :
    (neighborhood L.M.graph a).card = 3 := by
  rw [L.port_neighbors a ha]
  have hm := L.mate_mem _ ha
  have ht := L.attach_mem _ ha
  have h1 := (L.port_ne_hub hm).symm
  have h2 : L.M.u ≠ L.attach a := fun he => L.hub_out (he.symm ▸ ht)
  have h3 : L.mate a ≠ L.attach a := fun he => L.disjoint _ hm (he.symm ▸ ht)
  exact Finset.card_eq_three.mpr ⟨_,_,_,h1,h2,h3,rfl⟩

theorem outside_iff {x y : ℕ} (hx : x ∈ L.core)
    (hy : y ∈ neighborhood L.M.graph x) (hn : y ∉ L.core) :
    (y = L.M.u ∧ x = L.M.v) ∨ (y ∈ L.ports ∧ x = L.attach y) := by
  obtain ⟨hy,hxy⟩ := mem_neighborhood.mp hy
  have hne : x ≠ L.M.u := fun he => L.hub_out (he ▸ hx)
  have hmem := mem_neighborhood.mpr ⟨L.declared _ hx,hxy.symm⟩
  rcases L.vertices _ hy with rfl | h | h
  · rw [L.hub_neighbors,Finset.mem_insert] at hmem
    exact Or.inl ⟨rfl, hmem.resolve_right (fun hh => L.disjoint _ hh hx)⟩
  · rw [L.port_neighbors _ h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact Or.inr ⟨h,(hmem.resolve_left hne).resolve_left
      (fun he => L.disjoint _ (L.mate_mem _ h) (he ▸ hx))⟩
  · exact (hn h).elim

/-- Marked tours, and their structural description by a chosen spoke. -/
structure Tour (p : List ℕ) : Prop where
  valid : IsTour L.M.graph p
  mark : Uses p L.M.u L.M.v

structure Exit (p : List ℕ) (a : ℕ) : Prop where
  port : a ∈ L.ports
  hub : ∀ z, Uses p L.M.u z ↔ z = L.M.v ∨ z = a

variable {L} {p : List ℕ}

theorem Tour.unique_exit (hp : L.Tour p) : ∃! a, L.Exit p a := by
  obtain ⟨a,ha,he⟩ := unique_other hp.valid hp.mark
  have ha' := used_neighbor hp.valid ((he a).mpr (Or.inr rfl))
  rw [L.hub_neighbors,Finset.mem_insert] at ha'
  refine ⟨a,⟨ha'.resolve_left ha, he⟩,?_⟩
  intro b hb
  exact ((he b).mp ((hb.hub b).mpr (Or.inr rfl))).resolve_left (L.port_ne_start hb.port)

namespace Exit

variable {a : ℕ}

theorem spoke (ha : L.Exit p a) {z : ℕ} (hz : z ∈ L.ports) :
    Uses p z L.M.u ↔ z = a := by
  rw [show Uses p z L.M.u ↔ Uses p L.M.u z from ⟨Uses.symm,Uses.symm⟩,ha.hub]
  exact or_iff_right (L.port_ne_start hz)

/-- Away from the one chosen spoke, cubicity forces both other edges. -/
theorem through (ha : L.Exit p a) (hp : L.Tour p) {z : ℕ} (hz : z ∈ L.ports)
    (hne : z ≠ a) : Uses p z (L.mate z) ∧ Uses p z (L.attach z) := by
  have habs : ¬Uses p z L.M.u := fun he => hne ((ha.spoke hz).mp he)
  have miss := unique_omitted hp.valid (L.port_mem hz) (L.port_degree hz)
  have hub : L.M.u ∈ neighborhood L.M.graph z := by rw [L.port_neighbors _ hz]; simp
  have only : ∀ y ∈ neighborhood L.M.graph z, y ≠ L.M.u → Uses p z y := by
    intro y hy hne'
    by_contra h
    exact hne' (miss.unique ⟨hy,h⟩ ⟨hub,habs⟩)
  exact ⟨only _ (by rw [L.port_neighbors _ hz]; simp) (L.port_ne_hub (L.mate_mem _ hz)),
    only _ (by rw [L.port_neighbors _ hz]; simp)
      (fun he => L.hub_out (he ▸ L.attach_mem _ hz))⟩

/-- Every central edge on a paired wire survives, even at the chosen spoke,
because the mate is necessarily unchosen. -/
theorem wire (ha : L.Exit p a) (hp : L.Tour p) {z : ℕ} (hz : z ∈ L.ports) :
    Uses p z (L.mate z) := by
  by_cases he : z = a
  · subst z
    have h := (ha.through hp (L.mate_mem _ hz) (L.mate_ne _ hz)).1
    rw [L.mate_inv _ hz] at h
    exact h.symm
  · exact (ha.through hp hz he).1

/-- Exactly one attachment is missing. -/
theorem leg (ha : L.Exit p a) (hp : L.Tour p) {z : ℕ} (hz : z ∈ L.ports) :
    Uses p z (L.attach z) ↔ z ≠ a := by
  refine ⟨?_,fun hn => (ha.through hp hz hn).2⟩
  intro hu he
  subst z
  obtain ⟨w,hw,_⟩ := unique_omitted hp.valid (L.port_mem hz) (L.port_degree hz)
  rw [L.port_neighbors _ hz] at hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with ⟨rfl|rfl|rfl, h⟩
  · exact h ((ha.spoke hz).mpr rfl)
  · exact h (ha.wire hp hz)
  · exact h hu

/-- For a core vertex, every missing external neighbor must be precisely
the selected spoke, and this happens at its attachment. -/
theorem external_omitted (ha : L.Exit p a) (hp : L.Tour p) {x y : ℕ}
    (hx : x ∈ L.core) (hy : y ∈ neighborhood L.M.graph x)
    (hne : y ∉ L.core) (h : ¬Uses p x y) : y = a ∧ x = L.attach a := by
  rcases L.outside_iff hx hy hne with ⟨rfl,rfl⟩|⟨hport,rfl⟩
  · exact (h hp.mark.symm).elim
  · have he : y = a := by
      by_contra hn
      exact h (((ha.leg hp hport).mpr hn).symm)
    exact ⟨he,congrArg L.attach he⟩

theorem exposed (ha : L.Exit p a) (hp : L.Tour p) {y : ℕ}
    (hy : y ∈ neighborhood L.M.graph (L.attach a)) (hn : ¬Uses p (L.attach a) y) :
    y = a := by
  have hx := L.attach_mem _ ha.port
  have hmiss := unique_omitted hp.valid (L.declared _ hx) (L.core_degree _ hx)
  have hxy : L.attach a ∈ neighborhood L.M.graph a := by
    rw [L.port_neighbors _ ha.port]
    simp
  have hax := mem_neighborhood.mpr ⟨L.port_mem ha.port,(mem_neighborhood.mp hxy).2.symm⟩
  exact hmiss.unique ⟨hy,hn⟩ ⟨hax,fun h => (ha.leg hp ha.port).mp h.symm rfl⟩

end Exit

def Omitted (L : Layout) (p : List ℕ) (x y : ℕ) : Prop :=
  x ∈ L.core ∧ y ∈ L.core ∧ L.M.graph.toSimpleGraph.Adj x y ∧ ¬Uses p x y

/-- A matching on the core with a single uncovered vertex. -/
structure MatchingExcept (L : Layout) (m : ℕ → ℕ → Prop) (z : ℕ) : Prop where
  internal : ∀ {x y}, m x y → x ∈ L.core ∧ y ∈ L.core ∧ L.M.graph.toSimpleGraph.Adj x y
  symm : ∀ {x y}, m x y → m y x
  uncovered : ∀ y, ¬m z y
  cover : ∀ x ∈ L.core, x ≠ z → ∃! y, m x y

theorem Exit.matching {a : ℕ} (ha : L.Exit p a) (hp : L.Tour p) :
    L.MatchingExcept (L.Omitted p) (L.attach a) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  · exact fun h => ⟨h.2.1,h.1,h.2.2.1.symm,fun hh => h.2.2.2 hh.symm⟩
  · intro y h
    have he := ha.exposed hp (mem_neighborhood.mpr ⟨L.declared _ h.2.1,h.2.2.1⟩) h.2.2.2
    exact L.disjoint _ ha.port (he ▸ h.2.1)
  · intro x hx hn
    obtain ⟨y,⟨hy,hu⟩,hun⟩ := unique_omitted hp.valid (L.declared _ hx) (L.core_degree _ hx)
    have hc : y ∈ L.core := by
      by_contra h
      exact hn (ha.external_omitted hp hx hy h hu).2
    exact ⟨y, ⟨hx,hc,(mem_neighborhood.mp hy).2,hu⟩, fun z hz =>
      hun z ⟨mem_neighborhood.mpr ⟨L.declared _ hz.2.1,hz.2.2.1⟩,hz.2.2.2⟩⟩

theorem Exit.port_iff {a z : ℕ} (ha : L.Exit p a) (hp : L.Tour p) (hz : z ∈ L.ports)
    (y : ℕ) : Uses p z y ↔
      (y = L.M.u ∧ z = a) ∨ y = L.mate z ∨ (y = L.attach z ∧ z ≠ a) := by
  constructor
  · intro h
    have hN := used_neighbor hp.valid h
    rw [L.port_neighbors _ hz] at hN
    simp only [Finset.mem_insert,Finset.mem_singleton] at hN
    rcases hN with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,(ha.spoke hz).mp h⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨rfl,(ha.leg hp hz).mp h⟩)
  · rintro (⟨rfl,h⟩|rfl|⟨rfl,h⟩)
    · exact (ha.spoke hz).mpr h
    · exact ha.wire hp hz
    · exact (ha.leg hp hz).mpr h

/-- The exit and the omitted matching determine every undirected edge of
the tour. This includes both attachments of loops in the paired wiring. -/
theorem tour_unique {a : ℕ} {q : List ℕ} (hp : L.Tour p) (hq : L.Tour q)
    (ha : L.Exit p a) (hb : L.Exit q a)
    (he : ∀ x y, L.Omitted p x y ↔ L.Omitted q x y) :
    tourEdges p = tourEdges q := by
  have sub {r t : List ℕ} (hr : L.Tour r) (ht : L.Tour t)
      (har : L.Exit r a) (hat : L.Exit t a)
      (h : ∀ x y, L.Omitted r x y ↔ L.Omitted t x y) :
      tourEdges r ⊆ tourEdges t := by
    intro e hmem
    induction e using Sym2.inductionOn with
    | mk x y =>
      change Uses t x y
      have hn := used_neighbor hr.valid hmem
      have hx := used_neighbor hr.valid (Uses.symm hmem)
      rcases L.vertices _ (mem_neighborhood.mp hx).1 with rfl|hxp|hxc
      · exact (hat.hub _).mpr ((har.hub _).mp hmem)
      · exact (hat.port_iff ht hxp _).mpr ((har.port_iff hr hxp _).mp hmem)
      · rcases L.vertices _ (mem_neighborhood.mp hn).1 with rfl|hyp|hyc
        · exact Uses.symm ((hat.hub _).mpr ((har.hub _).mp (Uses.symm hmem)))
        · exact Uses.symm ((hat.port_iff ht hyp _).mpr
            ((har.port_iff hr hyp _).mp (Uses.symm hmem)))
        · by_contra hn'
          exact ((h x y).mpr ⟨hxc,hyc,(mem_neighborhood.mp hn).2,hn'⟩).2.2.2 hmem
  exact Finset.Subset.antisymm (sub hp hq ha hb he) (sub hq hp hb ha fun x y => (he x y).symm)

end Layout
end SmithOdd.Hub
