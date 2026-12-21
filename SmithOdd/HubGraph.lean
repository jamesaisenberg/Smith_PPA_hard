module

public import SmithOdd.HubConverse

/-! Explicit hub graph from a core and paired ports. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity

namespace Layout

variable (L : Layout)

/-- Paired ports have even cardinality, including when different ports
have the same attachment in the core. -/
theorem ports_even : Even L.ports.card := by
  let small := fun a => a < L.mate a
  have hpair : (L.ports.filter small).card = (L.ports.filter (fun z => ¬ small z)).card := by
    refine Finset.card_bij' (fun x _ => L.mate x) (fun y _ => L.mate y) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨L.mate_mem _ hx, by
        unfold small at *
        rw [L.mate_inv _ hx]
        exact Nat.not_lt_of_ge hs.le⟩
    · intro x hx
      obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨L.mate_mem _ hx, by
        unfold small at *
        rw [L.mate_inv _ hx]
        exact lt_of_le_of_ne (Nat.le_of_not_gt hs) (L.mate_ne _ hx)⟩
    · exact fun x hx => L.mate_inv _ (Finset.mem_filter.mp hx).1
    · exact fun y hy => L.mate_inv _ (Finset.mem_filter.mp hy).1
  exact ⟨_,(Finset.card_filter_add_card_filter_not (s := L.ports) small).symm.trans
    (congrArg (fun n => (L.ports.filter small).card + n) hpair.symm)⟩

theorem allOdd : AllOdd L.M.graph := by
  rintro ⟨x,hx⟩
  rw [← neighborhood_degree _ hx]
  rcases L.vertices _ hx with rfl|hp|hc
  · have hn : L.M.v ∉ L.ports := fun h => L.disjoint _ h L.start
    rw [L.hub_neighbors,Finset.card_insert_of_notMem hn]
    exact L.ports_even.add_odd odd_one
  · rw [L.port_degree hp]
    exact ⟨1,rfl⟩
  · rw [L.core_degree _ hc]
    exact ⟨1,rfl⟩

end Layout

/-- The input to hub expansion. Each port is a fresh vertex label. The
core vertex names can be any naturals disjoint from these and the hub.
Counting the marked leg separately allows the entry to have another port. -/
structure Wiring where
  G : Graph
  h : ℕ
  s : ℕ
  P : List ℕ
  mate : ℕ → ℕ
  attach : ℕ → ℕ
  start : s ∈ G.vertices
  fresh : h ∉ G.vertices
  outside : ∀ z ∈ P, z ∉ G.vertices
  hub_free : h ∉ P
  edges : ∀ x y, (x,y) ∈ G.edges → x ∈ G.vertices ∧ y ∈ G.vertices
  mate_mem : ∀ z ∈ P, mate z ∈ P
  mate_ne : ∀ z ∈ P, mate z ≠ z
  mate_inv : ∀ z ∈ P, mate (mate z) = z
  attach_mem : ∀ z ∈ P, attach z ∈ G.vertices
  cubic : ∀ x ∈ G.vertices, (neighborhood G x).card +
    (P.toFinset.filter fun z => attach z = x).card + (if x = s then 1 else 0) = 3

namespace Wiring

variable (W : Wiring)

def expanded : Graph :=
  ⟨W.h :: (W.G.vertices ++ W.P),
   (W.h,W.s) :: (W.G.edges ++ W.P.map (fun z => (W.h,z)) ++
     W.P.map (fun z => (z,W.mate z)) ++ W.P.map (fun z => (z,W.attach z)))⟩

@[simp] theorem mem_expanded (x : ℕ) :
    x ∈ W.expanded.vertices ↔ x = W.h ∨ x ∈ W.G.vertices ∨ x ∈ W.P := by
  simp [expanded]

theorem edge_mem (x y : ℕ) :
    (x,y) ∈ W.expanded.edges ↔
      (x = W.h ∧ y = W.s) ∨ (x,y) ∈ W.G.edges ∨
      (x = W.h ∧ y ∈ W.P) ∨ (x ∈ W.P ∧ y = W.mate x) ∨ (x ∈ W.P ∧ y = W.attach x) := by
  simp only [expanded, List.mem_cons,List.mem_append,List.mem_map,Prod.mk.injEq]
  grind

theorem central_edges {x y : ℕ} (hx : x ∈ W.G.vertices) (_hy : y ∈ W.G.vertices) :
    (x,y) ∈ W.expanded.edges ↔ (x,y) ∈ W.G.edges := by
  have h1 : x ≠ W.h := fun h => W.fresh (h ▸ hx)
  have h2 : x ∉ W.P := fun h => W.outside _ h hx
  simp [edge_mem,h1,h2]

theorem central_adj {x y : ℕ} (hx : x ∈ W.G.vertices) (hy : y ∈ W.G.vertices) :
    W.expanded.toSimpleGraph.Adj x y ↔ W.G.toSimpleGraph.Adj x y := by
  rw [Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj, W.central_edges hx hy, W.central_edges hy hx]

theorem hub_neighbors : neighborhood W.expanded W.h = insert W.s W.P.toFinset := by
  ext y
  have hf := W.fresh
  have hf' := W.hub_free
  have hs := W.start
  have h1 : (W.h,y) ∉ W.G.edges := fun h => hf (W.edges _ _ h).1
  have h2 : (y,W.h) ∉ W.G.edges := fun h => hf (W.edges _ _ h).2
  rw [mem_neighborhood,Graph.toSimpleGraph_adj,mem_expanded,edge_mem,edge_mem,
    Finset.mem_insert,List.mem_toFinset]
  grind

theorem port_neighbors {z : ℕ} (hz : z ∈ W.P) :
    neighborhood W.expanded z = {W.h,W.mate z,W.attach z} := by
  ext y
  have ht := W.attach_mem z hz
  have hn := W.mate_ne z hz
  have hm := W.mate_mem z hz
  have hne : z ≠ W.h := fun h => W.hub_free (h ▸ hz)
  have he := W.outside z hz
  have h1 : (z,y) ∉ W.G.edges := fun h => he (W.edges _ _ h).1
  have h2 : (y,z) ∉ W.G.edges := fun h => he (W.edges _ _ h).2
  have h3 : y ∈ W.P → z = W.mate y → y = W.mate z := by
    intro hy h
    rw [h,W.mate_inv y hy]
  have h4 : y ∈ W.P → z ≠ W.attach y := fun hy h => he (h.symm ▸ W.attach_mem y hy)
  have h5 := W.start
  rw [mem_neighborhood,Graph.toSimpleGraph_adj,mem_expanded,edge_mem,edge_mem,
    Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  grind


theorem neigh_symm {G : Graph} {x y : ℕ} (hx : x ∈ G.vertices) (hy : y ∈ G.vertices) :
    y ∈ neighborhood G x ↔ x ∈ neighborhood G y := by
  rw [mem_neighborhood,mem_neighborhood]
  exact ⟨fun h => ⟨hx,h.2.symm⟩,fun h => ⟨hy,h.2.symm⟩⟩

theorem hub_at_core {x : ℕ} (hx : x ∈ W.G.vertices) :
    W.h ∈ neighborhood W.expanded x ↔ x = W.s := by
  have hx' : x ∈ W.expanded.vertices := (W.mem_expanded _).mpr (Or.inr (Or.inl hx))
  have hh : W.h ∈ W.expanded.vertices := by simp
  have hn : x ∉ W.P := fun h => W.outside _ h hx
  rw [neigh_symm hx' hh, W.hub_neighbors, Finset.mem_insert,List.mem_toFinset]
  exact or_iff_left hn

theorem port_at_core {x z : ℕ} (hx : x ∈ W.G.vertices) (hz : z ∈ W.P) :
    z ∈ neighborhood W.expanded x ↔ W.attach z = x := by
  have hx' : x ∈ W.expanded.vertices := (W.mem_expanded _).mpr (Or.inr (Or.inl hx))
  have hz' : z ∈ W.expanded.vertices := (W.mem_expanded _).mpr (Or.inr (Or.inr hz))
  have hn : x ≠ W.h := fun h => W.fresh (h ▸ hx)
  have hm : x ≠ W.mate z := fun h => W.outside _ (W.mate_mem _ hz) (h ▸ hx)
  rw [neigh_symm hx' hz', W.port_neighbors hz]
  simp [hn,hm,eq_comm]

def attached (x : ℕ) := W.P.toFinset.filter fun z => W.attach z = x

theorem core_neighbors {x : ℕ} (hx : x ∈ W.G.vertices) :
    neighborhood W.expanded x =
      (neighborhood W.G x ∪ W.attached x) ∪ (if x = W.s then {W.h} else ∅) := by
  ext y
  have h1 : y ∈ (if x = W.s then ({W.h} : Finset ℕ) else ∅) ↔ y = W.h ∧ x = W.s := by
    split <;> simp_all only [Finset.mem_singleton,Finset.notMem_empty,and_true,and_false]
  rw [Finset.mem_union,Finset.mem_union,h1,attached,Finset.mem_filter,List.mem_toFinset]
  constructor
  · intro hy
    rcases (W.mem_expanded y).mp (mem_neighborhood.mp hy).1 with rfl|hc|hp
    · exact Or.inr ⟨rfl,(W.hub_at_core hx).mp hy⟩
    · exact Or.inl (Or.inl (mem_neighborhood.mpr
        ⟨hc,(W.central_adj hx hc).mp (mem_neighborhood.mp hy).2⟩))
    · exact Or.inl (Or.inr ⟨hp,(W.port_at_core hx hp).mp hy⟩)
  · rintro ((h|⟨hp,he⟩)|⟨rfl,he⟩)
    · obtain ⟨hy,hadj⟩ := mem_neighborhood.mp h
      exact mem_neighborhood.mpr ⟨(W.mem_expanded _).mpr (Or.inr (Or.inl hy)),
        (W.central_adj hx hy).mpr hadj⟩
    · exact (W.port_at_core hx hp).mpr he
    · exact (W.hub_at_core hx).mpr he

theorem core_degree {x : ℕ} (hx : x ∈ W.G.vertices) :
    (neighborhood W.expanded x).card = 3 := by
  have hd : Disjoint (neighborhood W.G x) (W.attached x) := by
    apply Finset.disjoint_left.mpr
    intro y hy he
    exact W.outside _ (List.mem_toFinset.mp (Finset.mem_filter.mp he).1) (mem_neighborhood.mp hy).1
  have hf : W.h ∉ neighborhood W.G x ∪ W.attached x := by
    intro he
    rcases Finset.mem_union.mp he with h|h
    · exact W.fresh (mem_neighborhood.mp h).1
    · exact W.hub_free (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  have he := W.cubic _ hx
  change (neighborhood W.G x).card + (W.attached x).card + (if x = W.s then 1 else 0) = 3 at he
  rw [W.core_neighbors hx]
  by_cases h : x = W.s
  · rw [ite_eq_left h,Finset.union_singleton,Finset.card_insert_of_notMem hf,
      Finset.card_union_of_disjoint hd]
    simpa [h] using he
  · rw [ite_eq_right h,Finset.union_empty,Finset.card_union_of_disjoint hd]
    simpa [h] using he

def marked : Double.Marked where
  graph := W.expanded
  u := W.h
  v := W.s
  hu := by simp
  hv := by simp [W.start]
  hmark := (mem_neighborhood.mp (show W.s ∈ neighborhood W.expanded W.h by
    rw [W.hub_neighbors]; simp)).2

/-- The expanded graph satisfies every condition used by the hub theorems. -/
def layout : Layout where
  M := W.marked
  core := W.G.vertices.toFinset
  ports := W.P.toFinset
  mate := W.mate
  attach := W.attach
  start := List.mem_toFinset.mpr W.start
  hub_out := fun h => W.fresh (List.mem_toFinset.mp h)
  disjoint z hz hx := W.outside z (List.mem_toFinset.mp hz) (List.mem_toFinset.mp hx)
  declared x hx := (W.mem_expanded _).mpr (Or.inr (Or.inl (List.mem_toFinset.mp hx)))
  hub_neighbors := W.hub_neighbors
  mate_mem z hz := List.mem_toFinset.mpr (W.mate_mem z (List.mem_toFinset.mp hz))
  mate_ne z hz := W.mate_ne z (List.mem_toFinset.mp hz)
  mate_inv z hz := W.mate_inv z (List.mem_toFinset.mp hz)
  attach_mem z hz := List.mem_toFinset.mpr (W.attach_mem z (List.mem_toFinset.mp hz))
  port_neighbors _ hz := W.port_neighbors (List.mem_toFinset.mp hz)
  core_degree _ hx := W.core_degree (List.mem_toFinset.mp hx)
  vertices x hx := by
    rw [List.mem_toFinset,List.mem_toFinset]
    change x = W.h ∨ x ∈ W.P ∨ x ∈ W.G.vertices
    exact (W.mem_expanded x).mp hx |>.imp_right or_comm.mp

theorem odd : AllOdd W.expanded := W.layout.allOdd

end Wiring
end SmithOdd.Hub
