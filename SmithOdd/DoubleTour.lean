module

public import SmithOdd.DoubleGraph

/-! Supply a doubled Hamiltonian cycle and recover a marked cycle
from the answer, forgetting the copy labels. -/

@[expose] public section

namespace SmithOdd.Double

open Cslib.Complexity

theorem edge_map (f : ℕ → ℕ) (l : List ℕ) :
    tourEdges (l.map f) = (tourEdges l).image (Sym2.map f) := by
  have he : (l.map f).drop 1 ++ (l.map f).take 1 =
      (l.drop 1 ++ l.take 1).map f := by
    rw [List.map_append]
    simp
  simp only [tourEdges, he, List.zip_map, List.map_map,
    List.toFinset_map, Finset.image_image]
  rfl

theorem edge_reverse {p : List ℕ} (h : 2 ≤ p.length) :
    tourEdges p.reverse = tourEdges p := by
  have sub (l : List ℕ) (hl : 2 ≤ l.length) : tourEdges l ⊆ tourEdges l.reverse := by
    intro e he
    obtain ⟨a,b,t,r,rfl⟩ := Cut.edge_start hl he
    have rr : l.reverse.IsRotated (b :: a :: t.reverse) := by
      have hh := r.reverse
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hh
      exact hh.trans List.isRotated_append
    rw [Sym2.eq_swap]
    exact Cut.start_edge rr
  exact Finset.Subset.antisymm (by simpa using sub p.reverse (by simpa using h)) (sub p h)

def splice (p : List ℕ) := p.map (tag false) ++ p.reverse.map (tag true)

@[simp] theorem splice_filter (p : List ℕ) (i : Bool) :
    (splice p).filter (keep i) = (if i then p.reverse else p).map (tag i) := by
  cases i <;> simp [splice,List.filter_map,Function.comp_def]

@[simp] theorem lower_tag (p : List ℕ) (i : Bool) : (p.map (tag i)).map base = p := by
  simp [List.map_map,Function.comp_def]

theorem slice_edges (p : List ℕ) (i : Bool) (h : 2 ≤ p.length) :
    tourEdges ((splice p).filter (keep i)) = (tourEdges p).image (Sym2.map (tag i)) := by
  rw [splice_filter, edge_map]
  cases i <;> simp [edge_reverse h]

namespace Marked

variable (M : Marked)

/-- The order begins at one marked endpoint and ends at the other. -/
structure Route (p : List ℕ) : Prop where
  original : IsTour M.graph p
  begins : p.head? = some M.u
  ends : p.getLast? = some M.v
  internal : p.IsChain (fun x y => M.graph.toSimpleGraph.Adj x y ∧ s(x,y) ≠ M.mark)

theorem splice_valid {p : List ℕ} (h : M.Route p) : IsTour M.doubled (splice p) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨h.original.1.map (tag_inj _), (List.nodup_reverse.mpr h.original.1).map (tag_inj _),?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp
  · intro v
    obtain ⟨i,x,rfl⟩ := tag_cases v
    cases i <;> simp [splice,h.original.2.1]
  · have hlen := h.original.2.2.1
    simp only [splice,List.length_map,List.length_append,List.length_reverse]
    omega
  · have ha (i : Bool) : (p.map (tag i)).IsChain M.doubled.toSimpleGraph.Adj :=
      (List.isChain_map _).mpr (h.internal.imp fun _ _ ha => (M.same_adj i _ _).mpr ha)
    have hb : (p.reverse.map (tag true)).IsChain M.doubled.toSimpleGraph.Adj := by
      rw [List.map_reverse,List.isChain_reverse]
      exact (ha true).imp fun _ _ hh => hh.symm
    have hpath : (splice p).IsChain M.doubled.toSimpleGraph.Adj := by
      apply (ha false).append hb
      simp only [List.getLast?_map,List.head?_map,List.head?_reverse,h.ends,Option.map_some,
        Option.mem_def, Option.some.injEq]
      rintro x rfl y rfl
      exact (M.cross_adj false _ _).mpr ⟨rfl,Or.inr rfl⟩
    have hs : (splice p).head? = some (tag false M.u) := by
      simp [splice,List.head?_append,h.begins]
    have he : (splice p).getLast? = some (tag true M.u) := by
      simp [splice,List.getLast?_append,h.begins]
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hs
    rw [ht,Cycle.chain_coe_cons, ← List.cons_append, ← ht]
    apply hpath.append (List.IsChain.singleton _)
    rw [he]
    simp only [List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro x rfl y rfl
    exact (M.cross_adj true _ _).mpr ⟨rfl,Or.inl rfl⟩

def output {p : List ℕ} (ho : AllOdd M.graph) (h : M.Route p) : Instance :=
  ⟨(M.doubled,splice p),M.odd ho,M.splice_valid h⟩


/-- Project a cyclic vertex list onto one copy and forget its tag. -/
def project (i : Bool) (q : List ℕ) := (q.filter (keep i)).map base

theorem retag (i : Bool) (q : List ℕ) :
    (project i q).map (tag i) = q.filter (keep i) := by
  rw [project,List.map_map]
  conv => rhs; rw [← List.map_id (q.filter (keep i))]
  apply List.map_inj_left.mpr
  intro x hx
  have hc : color x = i := of_decide_eq_true (List.mem_filter.mp hx).2
  simp only [Function.comp_apply,← hc,tag_base,id]

theorem project_ok {p q : List ℕ} (hp : IsTour M.graph p) (hq : IsTour M.doubled q)
    (i : Bool) : IsTour M.graph (project i q) ∧ M.mark ∈ tourEdges (project i q) := by
  let c := M.side i hp
  have one := Cut.side_crosses c hq
  have hret := retag i q
  have hn := M.enough i hq hp
  have hlen : 3 ≤ (project i q).length := by simpa [project] using hn
  have hm : Sym2.map (tag i) M.mark ∈ tourEdges (q.filter (keep i)) := one.1
  have hmap : (tourEdges (project i q)).image (Sym2.map (tag i)) =
      tourEdges (q.filter (keep i)) := by rw [← edge_map, hret]
  refine ⟨⟨?_,?_,hlen,?_⟩,?_⟩
  · apply (List.nodup_map_iff (tag_inj i)).mp
    rw [hret]
    exact hq.1.filter _
  · intro x
    have he : tag i x ∈ (project i q).map (tag i) ↔ x ∈ project i q := by
      simp
    rw [← he, hret, List.mem_filter, hq.2.1, tag_mem]
    simp
  · have hall : ∀ e ∈ tourEdges (project i q), e ∈ M.graph.toSimpleGraph.edgeSet := by
      intro e he
      have htag : Sym2.map (tag i) e ∈ tourEdges (q.filter (keep i)) := by
        rw [← hmap]
        exact Finset.mem_image_of_mem _ he
      rcases Cut.filtered_edge c.toBoundary hq (le_trans (by decide) hn) htag with hh|hh
      · induction e using Sym2.inductionOn with
        | mk x y =>
          exact ((M.same_adj i x y).mp (Cut.endpoints hq hh).2.2).1
      · have ee : e = M.mark := Sym2.map.injective (tag_inj i) hh
        rw [ee]
        exact M.hmark
    exact (Cut.all_edges_iff _ (fun e => e ∈ M.graph.toSimpleGraph.edgeSet)).mp hall
  · rw [← hmap,Finset.mem_image] at hm
    obtain ⟨e,he,heq⟩ := hm
    exact (Sym2.map.injective (tag_inj i) heq) ▸ he

theorem project_changed {p q : List ℕ} (hp : IsTour M.graph p) (i : Bool)
    (h : tourEdges (q.filter (keep i)) ≠ tourEdges ((splice p).filter (keep i))) :
    tourEdges (project i q) ≠ tourEdges p := by
  intro he
  apply h
  rw [slice_edges p i (le_trans (by decide) hp.2.2.1), ← he, ← edge_map, retag]

def select (p q : List ℕ) : Bool :=
  decide (tourEdges (project false q) = tourEdges p)

def recover (p q : List ℕ) := project (select p q) q

theorem recover_ok {p q : List ℕ} (ho : AllOdd M.graph) (h : M.Route p)
    (hq : Another (M.output ho h) q) :
    IsTour M.graph (recover p q) ∧ M.mark ∈ tourEdges (recover p q) ∧
      tourEdges (recover p q) ≠ tourEdges p := by
  have hproj := M.project_ok h.original hq.1 (select p q)
  refine ⟨hproj.1,hproj.2,?_⟩
  unfold recover select
  by_cases he : tourEdges (project false q) = tourEdges p
  · rw [decide_eq_true he]
    rcases Cut.changed_side (M.side false h.original) (M.side true h.original)
        (M.cover h.original) hq.1 (M.splice_valid h) hq.2 with h0|h1
    · exact (M.project_changed h.original false h0 he).elim
    · exact M.project_changed h.original true h1
  · rw [decide_eq_false he]
    exact he

theorem certificate_ok {p : List ℕ} (ho : AllOdd M.graph) (h : M.Route p)
    {w : List Bool} (hw : SMITH_odd (M.output ho h) w) :
    let r := recover p (Graph.decodeVertexList M.doubled.vertices w)
    IsTour M.graph r ∧ M.mark ∈ tourEdges r ∧ tourEdges r ≠ tourEdges p :=
  M.recover_ok ho h hw.2


/-- Closing one side adds precisely the marked edge to the internal edges.
The side projection is therefore determined by the undirected tour edge set. -/
theorem filtered_ext {p q r : List ℕ} (hr : IsTour M.graph r)
    (hp : IsTour M.doubled p) (hq : IsTour M.doubled q) (i : Bool)
    (he : tourEdges p = tourEdges q) :
    tourEdges (p.filter (keep i)) = tourEdges (q.filter (keep i)) := by
  have sub {a b : List ℕ} (ha : IsTour M.doubled a) (hb : IsTour M.doubled b)
      (h : tourEdges a = tourEdges b) :
      tourEdges (a.filter (keep i)) ⊆ tourEdges (b.filter (keep i)) := by
    intro e he
    have hlen : 2 ≤ (a.filter (keep i)).length := le_trans (by decide) (M.enough i ha hr)
    rcases Cut.filtered_edge (M.side i hr).toBoundary ha hlen he with h'|h'
    · rw [h] at h'
      obtain ⟨x,y,t,r,rfl⟩ := Cut.edge_start hlen he
      exact Cut.keep_edge (le_trans (by decide) hb.2.2.1) h'
        (List.mem_filter.mp (r.mem_iff.mpr (by simp))).2
        (List.mem_filter.mp (r.mem_iff.mpr (by simp))).2
    · rw [h']
      exact (Cut.side_crosses (M.side i hr) hb).1
  exact Finset.Subset.antisymm (sub hp hq he) (sub hq hp he.symm)

theorem encode_new {p q : List ℕ} (ho : AllOdd M.graph) (hp : M.Route p) (hq : M.Route q)
    (hne : tourEdges q ≠ tourEdges p) : Another (M.output ho hp) (splice q) := by
  refine ⟨M.splice_valid hq,?_⟩
  intro he
  have heq := M.filtered_ext hp.original (M.splice_valid hq) (M.splice_valid hp) false he
  rw [slice_edges q _ (le_trans (by decide) hq.original.2.2.1),
    slice_edges p _ (le_trans (by decide) hp.original.2.2.1)] at heq
  exact hne (Finset.image_injective (Sym2.map.injective (tag_inj false)) heq)


theorem route_of_endpoints {p : List ℕ} (hp : IsTour M.graph p)
    (hu : p.head? = some M.u) (hv : p.getLast? = some M.v) : M.Route p := by
  have hchain : p.IsChain M.graph.toSimpleGraph.Adj := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hu
    have h := hp.2.2.2
    rw [Cycle.chain_coe_cons, ← List.cons_append] at h
    exact h.left_of_append
  refine ⟨hp,hu,hv,List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_⟩
  intro x y l r he
  refine ⟨List.isChain_iff_forall_rel_of_append_cons_cons.mp hchain he, ?_⟩
  intro hm
  have hu' : M.u ∈ [x,y] := by
    rcases Sym2.eq_iff.mp hm with ⟨h,_⟩ | ⟨_,h⟩ <;> simp [h]
  have hv' : M.v ∈ [x,y] := by
    rcases Sym2.eq_iff.mp hm with ⟨_,h⟩ | ⟨h,_⟩ <;> simp [h]
  subst p
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons a t =>
      have heq : a = M.u := by simpa using hu
      apply False.elim
      apply (List.nodup_cons.mp hp.1).1
      have hx : M.u ∈ [x,y] ++ r := List.mem_append_left _ hu'
      exact List.mem_append_right _ (heq.symm ▸ hx)
  subst l
  have hr : r = [] := by
    by_contra hn
    have heq : r.getLast hn = M.v := by
      change ([x,y] ++ r).getLast? = some M.v at hv
      rw [List.getLast?_append,List.getLast?_eq_some_getLast hn] at hv
      exact Option.some.inj hv
    have hn' : ([x,y] ++ r).Nodup := hp.1
    exact (List.nodup_append.mp hn').2.2 M.v hv' _ (List.getLast_mem hn) heq.symm
  subst r
  simpa using hp.2.2.1

theorem reverse_tour {p : List ℕ} (hp : IsTour M.graph p) : IsTour M.graph p.reverse := by
  refine ⟨List.nodup_reverse.mpr hp.1,fun x => List.mem_reverse.trans (hp.2.1 x),
    by simpa using hp.2.2.1,?_⟩
  have edges : ∀ e ∈ tourEdges p, e ∈ M.graph.toSimpleGraph.edgeSet :=
    (Cut.all_edges_iff _ (fun e => e ∈ M.graph.toSimpleGraph.edgeSet)).mpr hp.2.2.2
  rw [← edge_reverse (le_trans (by decide) hp.2.2.1)] at edges
  exact (Cut.all_edges_iff _ (fun e => e ∈ M.graph.toSimpleGraph.edgeSet)).mp edges

/-- Rotation and possibly reversing the traversal turn any marked Hamiltonian
cycle into a route from u to v with the mark used only for closure. -/
theorem exists_route {p : List ℕ} (hp : IsTour M.graph p)
    (hm : M.mark ∈ tourEdges p) :
    ∃ q, M.Route q ∧ tourEdges q = tourEdges p := by
  obtain ⟨a,b,t,r,he⟩ := Cut.edge_start (le_trans (by decide) hp.2.2.1) hm
  have rr : p.IsRotated (b :: (t ++ [a])) :=
    r.trans (List.isRotated_append (l := [a]) (l' := b :: t))
  have ht := Cut.tour_of_rotated hp rr
  have heq := (Cut.edges_rotated rr).symm
  have hh : (b :: (t ++ [a])).head? = some b := rfl
  have hl : (b :: (t ++ [a])).getLast? = some a := by
    rw [← List.cons_append]
    exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨hb,ha⟩
  · refine ⟨_, M.route_of_endpoints (M.reverse_tour ht) ?_ ?_,
      (edge_reverse (le_trans (by decide) ht.2.2.1)).trans heq⟩
    · rw [List.head?_reverse,hl,ha]
    · rw [List.getLast?_reverse,hh,hb]
  · exact ⟨_, M.route_of_endpoints ht (by rw [hh,hb]) (by rw [hl,ha]), heq⟩

/-- Exact equivalence of solution existence. No global Smith parity
theorem is required in either direction. -/
theorem doubled_iff {p : List ℕ} (ho : AllOdd M.graph) (hp : M.Route p) :
    (∃ w, SMITH_odd (M.output ho hp) w) ↔
    ∃ q, IsTour M.graph q ∧ M.mark ∈ tourEdges q ∧ tourEdges q ≠ tourEdges p := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,M.certificate_ok ho hp hw⟩
  · rintro ⟨q,hq,hm,hne⟩
    obtain ⟨r,hr,he⟩ := M.exists_route hq hm
    exact (hasWitness_iff _).mpr ⟨_,M.encode_new ho hp hr (he ▸ hne)⟩

end Marked
end SmithOdd.Double
