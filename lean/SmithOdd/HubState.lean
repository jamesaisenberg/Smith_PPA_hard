module

public import SmithOdd.HubWalk

/-! The hub construction on explicit finite lists. Exit and missing edges
are the only data exchanged between a core compiler and a marked tour. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM Double

/-- Equality of states ignores order, orientation and repetitions of
the edges in their representations. -/
structure State where
  port : ℕ
  missing : ℕ → ℕ → Prop

def State.Valid (L : Layout) (r : State) : Prop :=
  r.port ∈ L.ports ∧ L.MatchingExcept r.missing (L.attach r.port) ∧
    L.CoreJoined r.port r.missing

def State.Realizes (L : Layout) (r : State) (p : List ℕ) : Prop :=
  L.Tour p ∧ L.Exit p r.port ∧ L.Omitted p = r.missing

variable {L : Layout} {p q : List ℕ} {r t : State}

theorem State.valid_iff : r.Valid L ↔ ∃ p, r.Realizes L p :=
  Layout.characterization.symm

theorem State.Realizes.valid (h : r.Realizes L p) : r.Valid L :=
  State.valid_iff.mpr ⟨p,h⟩

theorem State.Realizes.transfer (hp : r.Realizes L p) (hq : IsTour L.M.graph q)
    (he : tourEdges q = tourEdges p) : r.Realizes L q := by
  refine ⟨⟨hq,?_⟩,⟨hp.2.1.port,?_⟩,?_⟩
  · unfold Uses
    rw [he]
    exact hp.1.mark
  · intro x
    rw [← hp.2.1.hub]
    unfold Uses
    rw [he]
  · rw [← hp.2.2]
    unfold Layout.Omitted Uses
    rw [he]

theorem State.Realizes.eq_iff (hp : r.Realizes L p) (hq : t.Realizes L q) :
    r = t ↔ tourEdges p = tourEdges q := by
  constructor
  · rintro rfl
    exact Layout.tour_unique hp.1 hq.1 hp.2.1 hq.2.1 (by rw [hp.2.2,hq.2.2]; simp)
  · intro he
    have ht := hq.transfer hp.1.valid he
    have ha : r.port = t.port := hp.1.unique_exit.unique hp.2.1 ht.2.1
    have hm : r.missing = t.missing := hp.2.2.symm.trans ht.2.2
    cases r; cases t
    exact congrArg₂ State.mk ha hm

abbrev Code := ℕ × List (ℕ × ℕ)
abbrev encCode := encProd encNat encEdgeList

def state (d : Code) : State :=
  ⟨d.1, (Graph.mk [] d.2).toSimpleGraph.Adj⟩

def tourGraph (p : List ℕ) : Graph := ⟨[],p.zip (p.drop 1 ++ p.take 1)⟩

theorem tour_adj (p : List ℕ) {x y : ℕ} (hne : x ≠ y) :
    (tourGraph p).toSimpleGraph.Adj x y ↔ Uses p x y := by
  simp only [Graph.toSimpleGraph_adj,ne_eq,hne,not_false_eq_true,true_and,tourGraph,Uses,tourEdges,List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro (h|h)
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,Sym2.eq_swap⟩
  · rintro ⟨⟨a,b⟩,hab,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab

namespace Wiring

variable (W : Wiring)

def decode (p : List ℕ) : Code :=
  ((W.P.filter (fun z => (tourGraph p).adjBool W.h z)).getD 0 0,
   W.G.edges.filter (fun e => !(tourGraph p).adjBool e.1 e.2))

theorem decode_port {a : ℕ} (ha : W.layout.Exit p a) : (W.decode p).1 = a := by
  have test (z : ℕ) (hz : z ∈ W.P) : (tourGraph p).adjBool W.h z = true ↔ z = a := by
    have hport : z ∈ W.layout.ports := List.mem_toFinset.mpr hz
    have hn : W.h ≠ z := (W.layout.port_ne_hub hport).symm
    rw [Graph.adjBool_eq_true_iff,tour_adj _ hn]
    exact (ha.hub z).trans (or_iff_right (W.layout.port_ne_start hport))
  have hport : a ∈ W.P := List.mem_toFinset.mp ha.port
  exact first_unique (List.mem_filter.mpr ⟨hport,(test _ hport).mpr rfl⟩)
    (fun z hz => (test _ (List.mem_filter.mp hz).1).mp (List.mem_filter.mp hz).2)

theorem decode_missing (p : List ℕ) : (state (W.decode p)).missing = W.layout.Omitted p := by
  funext x y
  apply propext
  change (Graph.mk [] (W.decode p).2).toSimpleGraph.Adj x y ↔
    x ∈ W.G.vertices.toFinset ∧ y ∈ W.G.vertices.toFinset ∧ W.expanded.toSimpleGraph.Adj x y ∧
      ¬Uses p x y
  rw [Graph.toSimpleGraph_adj]
  simp only [decode,
    List.mem_filter,Bool.not_eq_true',Graph.adjBool_eq_false_iff,List.mem_toFinset]
  constructor
  · rintro ⟨hne,h|h⟩
    · obtain ⟨hx,hy⟩ := W.edges _ _ h.1
      exact ⟨hx,hy,(W.central_adj hx hy).mpr (Graph.toSimpleGraph_adj.mpr ⟨hne,Or.inl h.1⟩),
        fun hu => h.2 ((tour_adj _ hne).mpr hu)⟩
    · obtain ⟨hy,hx⟩ := W.edges _ _ h.1
      exact ⟨hx,hy,(W.central_adj hx hy).mpr (Graph.toSimpleGraph_adj.mpr ⟨hne,Or.inr h.1⟩),
        fun hu => h.2 ((tour_adj _ hne.symm).mpr hu.symm)⟩
  · rintro ⟨hx,hy,hadj,hu⟩
    obtain ⟨hne,h|h⟩ := Graph.toSimpleGraph_adj.mp ((W.central_adj hx hy).mp hadj)
    · exact ⟨hne,Or.inl ⟨h,fun hh => hu ((tour_adj _ hne).mp hh)⟩⟩
    · exact ⟨hne,Or.inr ⟨h,fun hh => hu ((tour_adj _ hne.symm).mp hh).symm⟩⟩

theorem realizes_decode (hp : W.layout.Tour p) : (state (W.decode p)).Realizes W.layout p := by
  obtain ⟨a,ha,_⟩ := hp.unique_exit
  exact ⟨hp,show W.layout.Exit p (W.decode p).1 by rw [W.decode_port ha]; exact ha,
    (W.decode_missing p).symm⟩

def droppedGraph (d : Code) : Graph :=
  ⟨[],(d.1,W.attach d.1) :: (d.2 ++
    (W.P.filter (fun z => decide (z ≠ d.1))).map (fun z => (W.h,z)))⟩

def selectedGraph (d : Code) : Graph :=
  ⟨W.expanded.vertices,W.expanded.edges.filter (fun e => !(W.droppedGraph d).adjBool e.1 e.2)⟩

theorem dropped_adj (d : Code) {x y : ℕ} (hne : x ≠ y) :
    (W.droppedGraph d).toSimpleGraph.Adj x y ↔ W.layout.Dropped d.1 (state d).missing x y := by
  change (W.droppedGraph d).toSimpleGraph.Adj x y ↔
    (Graph.mk [] d.2).toSimpleGraph.Adj x y ∨ s(x,y) = s(d.1,W.attach d.1) ∨
    ∃ z ∈ W.P.toFinset, z ≠ d.1 ∧ s(x,y) = s(W.h,z)
  simp only [Graph.toSimpleGraph_adj,droppedGraph,List.mem_cons,List.mem_append,
    Prod.mk.injEq,List.mem_map,List.mem_filter,decide_eq_true_eq,Sym2.eq_iff,List.mem_toFinset]
  grind

theorem selected_adj (d : Code) {x y : ℕ} (hx : x ∈ W.expanded.vertices)
    (hy : y ∈ W.expanded.vertices) :
    (W.selectedGraph d).toSimpleGraph.Adj x y ↔ W.layout.Selected d.1 (state d).missing x y := by
  change (W.selectedGraph d).toSimpleGraph.Adj x y ↔
    x ∈ W.expanded.vertices ∧ y ∈ neighborhood W.expanded x ∧
    ¬W.layout.Dropped d.1 (state d).missing x y
  rw [Graph.toSimpleGraph_adj,mem_neighborhood]
  simp only [selectedGraph,List.mem_filter,Bool.not_eq_true',Graph.adjBool_eq_false_iff,
    hx,hy,true_and]
  constructor
  · rintro ⟨hne,h|h⟩
    · exact ⟨Graph.toSimpleGraph_adj.mpr ⟨hne,Or.inl h.1⟩, fun hd =>
        h.2 ((W.dropped_adj _ hne).mpr hd)⟩
    · exact ⟨Graph.toSimpleGraph_adj.mpr ⟨hne,Or.inr h.1⟩, fun hd =>
        h.2 ((W.dropped_adj _ hne).mpr hd).symm⟩
  · rintro ⟨ha,hd⟩
    obtain ⟨hne,h|h⟩ := Graph.toSimpleGraph_adj.mp ha
    · exact ⟨hne,Or.inl ⟨h,fun had => hd ((W.dropped_adj _ hne).mp had)⟩⟩
    · exact ⟨hne,Or.inr ⟨h,fun had => hd ((W.dropped_adj _ hne).mp had.symm)⟩⟩

def order (d : Code) := Walk.traverse (W.selectedGraph d) W.h W.s

theorem order_spec {d : Code} (hd : (state d).Valid W.layout) :
    W.marked.Route (W.order d) ∧ (state d).Realizes W.layout (W.order d) := by
  obtain ⟨p,hp⟩ := State.valid_iff.mp hd
  have he (x : ℕ) (hx : x ∈ W.expanded.vertices) (y : ℕ) (hy : y ∈ W.expanded.vertices) :
      (W.selectedGraph d).toSimpleGraph.Adj x y ↔ Uses p x y := by
    rw [hp.2.1.selected hp.1, hp.2.2]
    exact W.selected_adj d hx hy
  obtain ⟨hr,hq⟩ := Walk.Selection.of_tour (G := W.selectedGraph d) (M := W.marked)
    hp.1.valid hp.1.mark rfl he
  exact ⟨hr,hp.transfer hr.original hq⟩

def input (d : Code) (hd : (state d).Valid W.layout) : Double.Input :=
  ⟨W.marked,W.order d,W.odd,(W.order_spec hd).1⟩

end Wiring
end SmithOdd.Hub
