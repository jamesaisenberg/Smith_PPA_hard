module

public import SmithOdd.Problem

/-!
A Hamiltonian tour on a graph with a two-edge cut uses both edges. Filtering
that tour to one side closes the path at the two boundary vertices. This
works for any starting point and direction of the supplied vertex list.
-/

@[expose] public section

namespace SmithOdd.Cut

open Cslib.Complexity

theorem edges_rotated {p q : List ℕ} (h : p.IsRotated q) : tourEdges p = tourEdges q := by
  have form (l : List ℕ) :
      tourEdges l = (List.zipWith Sym2.mk l (l.rotate 1)).toFinset := by
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [tourEdges, List.zip_eq_zipWith, List.map_zipWith,
        List.rotate_cons_succ, List.rotate_zero, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero]
  obtain ⟨n, rfl⟩ := h
  rw [form, form, List.rotate_rotate, Nat.add_comm n 1, ← List.rotate_rotate,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  ext e
  simpa only [List.mem_toFinset] using
    ((List.rotate_perm (List.zipWith Sym2.mk p (p.rotate 1)) n).mem_iff (a := e)).symm

theorem filter_rotated {p q : List ℕ} (f : ℕ → Bool) (h : p.IsRotated q) :
    (p.filter f).IsRotated (q.filter f) := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn, List.filter_append]
  have h' : p.filter f = (p.take n).filter f ++ (p.drop n).filter f := by
    rw [← List.filter_append, List.take_append_drop]
  rw [h']
  exact List.isRotated_append

/-- Test every edge by testing each consecutive pair of a closed walk. -/
theorem all_edges_iff (p : List ℕ) (P : Sym2 ℕ → Prop) :
    (∀ e ∈ tourEdges p, P e) ↔ (p : Cycle ℕ).Chain (fun a b => P s(a, b)) := by
  have aux (a z : ℕ) (l : List ℕ) :
      (∀ e ∈ List.zipWith Sym2.mk (a :: l) (l ++ [z]), P e) ↔
      (a :: (l ++ [z])).IsChain (fun x y => P s(x, y)) := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      simp only [List.cons_append, List.zipWith_cons_cons, List.forall_mem_cons,
        List.isChain_cons_cons, ih b]
  cases p with
  | nil => simp [tourEdges]
  | cons a l =>
    simp only [tourEdges, List.zip_eq_zipWith, List.map_zipWith, List.mem_toFinset,
      Cycle.chain_coe_cons, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    exact aux a a l


/-- Every undirected edge of a tour can be exposed at its beginning by a rotation. -/
theorem edge_start {p : List ℕ} {e : Sym2 ℕ} (len : 2 ≤ p.length)
    (h : e ∈ tourEdges p) :
    ∃ a b t, p.IsRotated (a :: b :: t) ∧ e = s(a,b) := by
  have form : tourEdges p = (List.zipWith Sym2.mk p (p.rotate 1)).toFinset := by
    cases p with
    | nil => rfl
    | cons a l =>
      simp only [tourEdges, List.zip_eq_zipWith, List.map_zipWith,
        List.rotate_cons_succ, List.rotate_zero, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero]
  rw [form, List.mem_toFinset, List.mem_iff_getElem] at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [List.getElem_zipWith, List.getElem_rotate]
  simp only [List.length_zipWith, List.length_rotate, min_self] at hi
  have hq : 2 ≤ (p.rotate i).length := by simpa using len
  have hm := Nat.mod_lt (i+1) (show 0 < p.length by omega)
  have h' : s((p.rotate i)[0], (p.rotate i)[1]) = s(p[i], p[(i+1) % p.length]) := by
    simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hi, Nat.add_comm 1 i]
  obtain ⟨a, b, t, he⟩ : ∃ a b t, p.rotate i = a :: b :: t := by
    cases hrot : p.rotate i with
    | nil => simp [hrot] at hq
    | cons a l =>
      cases l with
      | nil => simp [hrot] at hq
      | cons b t => exact ⟨a,b,t,rfl⟩
  refine ⟨a,b,t,⟨i,he⟩,?_⟩
  simpa [he] using h'.symm

theorem start_edge {p t : List ℕ} {a b : ℕ} (h : p.IsRotated (a :: b :: t)) :
    s(a,b) ∈ tourEdges p := by
  rw [edges_rotated h]
  simp [tourEdges]

theorem start_adj {G : Graph} {p t : List ℕ} {a b : ℕ} (hp : IsTour G p)
    (h : p.IsRotated (a :: b :: t)) : G.toSimpleGraph.Adj a b := by
  have hc := hp.2.2.2
  rw [Cycle.coe_eq_coe.mpr h, Cycle.chain_coe_cons] at hc
  exact hc.rel

theorem tour_of_rotated {G : Graph} {p q : List ℕ} (hp : IsTour G p)
    (h : p.IsRotated q) : IsTour G q :=
  ⟨h.nodup_iff.mp hp.1, fun v => h.mem_iff.symm.trans (hp.2.1 v),
   h.perm.length_eq ▸ hp.2.2.1, Cycle.coe_eq_coe.mpr h ▸ hp.2.2.2⟩

/-- A cut with two possible endpoints on the selected side. -/
structure Boundary (G : Graph) where
  keep : ℕ → Bool
  u : ℕ
  v : ℕ
  cut : ∀ a b, keep a = true → keep b = false → G.toSimpleGraph.Adj a b → a = u ∨ a = v

variable {G : Graph}

def Boundary.mark (c : Boundary G) := s(c.u,c.v)

/-- Edges inside a side remain consecutive after filtering to that side. -/
theorem keep_edge {p : List ℕ} (len : 2 ≤ p.length) {u v : ℕ} (h : s(u,v) ∈ tourEdges p)
    {keep : ℕ → Bool} (hu : keep u = true) (hv : keep v = true) :
    s(u,v) ∈ tourEdges (p.filter keep) := by
  obtain ⟨a,b,t,r,he⟩ := edge_start len h
  have hab : keep a = true ∧ keep b = true := by
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  rw [he, edges_rotated (filter_rotated keep r)]
  simp only [List.filter_cons_of_pos hab.1, List.filter_cons_of_pos hab.2]
  exact start_edge (.refl _)


private theorem split_filter {k : ℕ → Bool} {p l r : List ℕ}
    (h : p.filter k = l ++ r) :
    ∃ x y, p = x ++ y ∧ x.filter k = l ∧ y.filter k = r := by
  induction p generalizing l with
  | nil =>
    obtain ⟨rfl,rfl⟩ : l = [] ∧ r = [] := by simpa using h.symm
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons a p ih =>
    cases ha : k a with
    | false =>
      simp only [List.filter_cons,ha,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨x,y,rfl,hx,hy⟩ := ih h
      exact ⟨a :: x,y,rfl,by simp [ha,hx],hy⟩
    | true =>
      cases l with
      | nil => exact ⟨[],a :: p,rfl,rfl,h⟩
      | cons b l =>
        simp only [List.filter_cons_of_pos ha, List.cons_append, List.cons.injEq] at h
        obtain ⟨x,y,rfl,hx,hy⟩ := ih h.2
        exact ⟨a :: x,y,rfl,by rw [List.filter_cons_of_pos ha, hx, h.1],hy⟩

private theorem lift_rotation {k : ℕ → Bool} {p q : List ℕ}
    (h : (p.filter k).IsRotated q) : ∃ t, p.IsRotated t ∧ t.filter k = q := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn]
  obtain ⟨x,y,he,hx,hy⟩ :=
    split_filter (List.take_append_drop n (p.filter k)).symm
  refine ⟨y ++ x, ?_, by rw [List.filter_append,hy,hx]⟩
  rw [he]
  exact List.isRotated_append

private theorem gap_edges {a b : ℕ} {l m : List ℕ} (hn : l ≠ [])
    (hp : IsTour G (a :: (l ++ b :: m))) :
    ∃ x ∈ l, ∃ y ∈ l, G.toSimpleGraph.Adj a x ∧ G.toSimpleGraph.Adj b y ∧
      s(a,x) ∈ tourEdges (a :: (l ++ b :: m)) ∧
      s(b,y) ∈ tourEdges (a :: (l ++ b :: m)) := by
  let x := l.head hn
  let y := l.getLast hn
  refine ⟨x,List.head_mem hn,y,List.getLast_mem hn,?_⟩
  have left : (a :: (l ++ b :: m)).IsRotated (a :: x :: (l.tail ++ b :: m)) := by
    have h : x :: l.tail = l := List.cons_head_tail hn
    rw [← List.cons_append (a := x), h]
  have right : (a :: (l ++ b :: m)).IsRotated (y :: b :: (m ++ (a :: l.dropLast))) := by
    have h : l.dropLast ++ [y] = l := List.dropLast_append_getLast hn
    have eq : a :: (l ++ b :: m) = (a :: l.dropLast) ++ (y :: b :: m) := by
      rw [List.cons_append]
      have h' : l.dropLast ++ y :: b :: m = l ++ b :: m :=
        calc _ = (l.dropLast ++ [y]) ++ (b :: m) := by simp
             _ = _ := by rw [h]
      rw [h']
    rw [eq]
    exact List.isRotated_append
  refine ⟨start_adj hp left, (start_adj hp right).symm, start_edge left, ?_⟩
  rw [Sym2.eq_swap]
  exact start_edge right

/-- A nonempty skipped segment begins and ends with a crossing edge. The
two retained endpoints are distinct, so they exhaust the two cut vertices. -/
theorem gap_mark (c : Boundary G) {a b : ℕ} {l m : List ℕ} (hn : l ≠ [])
    (hp : IsTour G (a :: (l ++ b :: m))) (ha : c.keep a = true) (hb : c.keep b = true)
    (hl : ∀ z ∈ l, ¬ c.keep z = true) :
    s(a,b) = c.mark ∧
      ∀ z, z = c.u ∨ z = c.v →
        ∃ w, c.keep w = false ∧ s(z,w) ∈ tourEdges (a :: (l ++ b :: m)) := by
  obtain ⟨x,hx,y,hy,hax,hby,hex,hey⟩ := gap_edges hn hp
  have hne : a ≠ b := by
    intro he
    exact (List.nodup_cons.mp hp.1).1 (by simp [he])
  have hf := Bool.eq_false_of_not_eq_true (hl x hx)
  have hg := Bool.eq_false_of_not_eq_true (hl y hy)
  have hm : s(a,b) = c.mark := by
    unfold Boundary.mark
    rw [Sym2.eq_iff]
    have h1 := c.cut _ _ ha hf hax
    have h2 := c.cut _ _ hb hg hby
    grind
  refine ⟨hm, ?_⟩
  intro z hz
  have hab : z = a ∨ z = b := by
    have hh := Sym2.eq_iff.mp hm
    grind
  rcases hab with rfl | rfl
  · exact ⟨x,hf,hex⟩
  · exact ⟨y,hg,hey⟩

theorem filtered_edge (c : Boundary G) {p : List ℕ} (hp : IsTour G p)
    (len : 2 ≤ (p.filter c.keep).length) {e : Sym2 ℕ}
    (he : e ∈ tourEdges (p.filter c.keep)) :
    e ∈ tourEdges p ∨ e = c.mark := by
  obtain ⟨a,b,t,r,rfl⟩ := edge_start len he
  obtain ⟨q,hq,hf⟩ := lift_rotation r
  obtain ⟨l,r,rfl,_,ha,hr⟩ := List.filter_eq_cons_iff.mp hf
  obtain ⟨d,m,rfl,hd,hb,_⟩ := List.filter_eq_cons_iff.mp hr
  have hrot : p.IsRotated (a :: (d ++ b :: (m ++ l))) := by
    simpa only [List.cons_append, List.append_assoc] using hq.trans List.isRotated_append
  by_cases h : d = []
  · subst d
    exact Or.inl (start_edge hrot)
  exact Or.inr (gap_mark c h (tour_of_rotated hp hrot) ha hb hd).1


private theorem split_gap {k : ℕ → Bool} {p : List ℕ}
    (len : 2 ≤ (p.filter k).length) (homit : ∃ x ∈ p, k x = false) :
    ∃ a b l m, p.IsRotated (a :: (l ++ b :: m)) ∧
      l ≠ [] ∧ k a = true ∧ k b = true ∧ ∀ z ∈ l, ¬ k z = true := by
  obtain ⟨z,hz,hk⟩ := homit
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hz
  have hr : (u ++ z :: v).IsRotated (z :: (v ++ u)) := List.isRotated_append
  have hlen := len.trans_eq (filter_rotated k hr).perm.length_eq
  rw [List.filter_cons_of_neg (by simp [hk])] at hlen
  obtain ⟨b,t,ht⟩ := List.exists_cons_of_ne_nil (l := (v ++ u).filter k)
    (by intro he; simp [he] at hlen)
  rw [ht] at hlen
  obtain ⟨l,r,hv,hl,hb,hf⟩ := List.filter_eq_cons_iff.mp ht
  have hne : r.reverse.filter k ≠ [] := by
    simp [List.filter_reverse, hf]
    intro he
    simp [he] at hlen
  obtain ⟨a,q,hq⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨s,m,he,hs,ha,_⟩ := List.filter_eq_cons_iff.mp hq
  have hh : r = m.reverse ++ a :: s.reverse := by
    simpa using congrArg List.reverse he
  refine ⟨a,b,s.reverse ++ z :: l,m.reverse,?_,by simp,ha,hb,?_⟩
  · rw [hv, hh] at hr
    have hrot := List.isRotated_append
      (l := z :: (l ++ (b :: m.reverse))) (l' := a :: s.reverse)
    simp only [List.cons_append,List.append_assoc] at hrot
    simpa only [List.append_assoc, List.cons_append] using hr.trans hrot
  · intro x hx
    simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact hs _ h
    · simp [hk]
    · exact hl _ h

/-- The filtered list uses the marked edge. Both of its endpoints cross
the cut in the original tour, in arbitrary starting order and orientation. -/
theorem both_cross (c : Boundary G) {p : List ℕ} (hp : IsTour G p)
    (len : 2 ≤ (p.filter c.keep).length) (homit : ∃ x ∈ p, c.keep x = false) :
    c.mark ∈ tourEdges (p.filter c.keep) ∧
      ∀ z, z = c.u ∨ z = c.v → ∃ w, c.keep w = false ∧ s(z,w) ∈ tourEdges p := by
  obtain ⟨a,b,l,m,r,hn,ha,hb,hl⟩ := split_gap len homit
  obtain ⟨hm,hcross⟩ := gap_mark c hn (tour_of_rotated hp r) ha hb hl
  rw [edges_rotated r]
  constructor
  · rw [← hm, edges_rotated (filter_rotated c.keep r), List.filter_cons_of_pos ha,
      List.filter_append, List.filter_eq_nil_iff.mpr hl, List.nil_append,
      List.filter_cons_of_pos hb]
    exact start_edge (.refl _)
  · exact hcross


/-- A side of a two-copy graph, after deleting the marked edge. The unique
neighbor across the cut of each endpoint is the corresponding vertex in
the other copy. -/
structure Side (G : Graph) extends Boundary G where
  absent : ¬ G.toSimpleGraph.Adj u v
  unique : ∀ a b d, keep a = true → keep b = false → keep d = false →
    G.toSimpleGraph.Adj a b → G.toSimpleGraph.Adj a d → b = d
  enough : ∀ p, IsTour G p → 3 ≤ (p.filter keep).length
  outside : ∃ x ∈ G.vertices, keep x = false

/-- Recover the endpoints and adjacency of any edge on the cyclic list. -/
theorem endpoints {p : List ℕ} (hp : IsTour G p) {a b : ℕ}
    (h : s(a,b) ∈ tourEdges p) :
    a ∈ p ∧ b ∈ p ∧ G.toSimpleGraph.Adj a b := by
  obtain ⟨x,y,t,r,hxy⟩ := edge_start (le_trans (by decide) hp.2.2.1) h
  have hx := r.mem_iff.mpr (show x ∈ x :: y :: t by simp)
  have hy := r.mem_iff.mpr (show y ∈ x :: y :: t by simp)
  have hadj := start_adj hp r
  rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy,hadj⟩
  · exact ⟨hy,hx,hadj.symm⟩

theorem side_crosses (c : Side G) {p : List ℕ} (hp : IsTour G p) :
    c.mark ∈ tourEdges (p.filter c.keep) ∧
      ∀ z, z = c.u ∨ z = c.v → ∃ w, c.keep w = false ∧ s(z,w) ∈ tourEdges p := by
  obtain ⟨x,hx,hf⟩ := c.outside
  exact both_cross c.toBoundary hp (le_trans (by decide) (c.enough p hp))
    ⟨x,(hp.2.1 x).mpr hx,hf⟩

/-- The internal edges on one side and the two crossing edges are forced
when its filtered tour is given. -/
theorem edge_of_projection (c : Side G) {p q : List ℕ} (hp : IsTour G p) (hq : IsTour G q)
    (he : tourEdges (p.filter c.keep) = tourEdges (q.filter c.keep))
    {a b : ℕ} (ha : c.keep a = true) (hab : s(a,b) ∈ tourEdges p) :
    s(a,b) ∈ tourEdges q := by
  have hadj := (endpoints hp hab).2.2
  cases hb : c.keep b with
  | true =>
    have hh := keep_edge (le_trans (by decide) hp.2.2.1) hab ha hb
    rw [he] at hh
    rcases filtered_edge c.toBoundary hq (le_trans (by decide) (c.enough q hq)) hh with h|h
    · exact h
    · exfalso
      apply c.absent
      rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact h1 ▸ h2 ▸ hadj
      · exact h1 ▸ h2 ▸ hadj.symm
  | false =>
    obtain ⟨w,hw,hew⟩ := (side_crosses c hq).2 a (c.cut _ _ ha hb hadj)
    have heq := c.unique _ _ _ ha hb hw hadj (endpoints hq hew).2.2
    exact heq.symm ▸ hew

/-- **Two-copy soundness.** Every different Hamiltonian cycle differs on
at least one side after we close both paths by their respective marks. -/
theorem changed_side (c d : Side G) (cover : ∀ a ∈ G.vertices, c.keep a = true ∨ d.keep a = true)
    {p q : List ℕ} (hp : IsTour G p) (hq : IsTour G q) (hne : tourEdges p ≠ tourEdges q) :
    tourEdges (p.filter c.keep) ≠ tourEdges (q.filter c.keep) ∨
    tourEdges (p.filter d.keep) ≠ tourEdges (q.filter d.keep) := by
  by_contra! he
  apply hne
  ext e
  induction e using Sym2.inductionOn with
  | mk a b =>
    constructor
    · intro h
      rcases cover a ((hp.2.1 a).mp (endpoints hp h).1) with ha|ha
      · exact edge_of_projection c hp hq he.1 ha h
      · exact edge_of_projection d hp hq he.2 ha h
    · intro h
      rcases cover a ((hq.2.1 a).mp (endpoints hq h).1) with ha|ha
      · exact edge_of_projection c hq hp he.1.symm ha h
      · exact edge_of_projection d hq hp he.2.symm ha h


/-- Keep the vertices of one side and restore the marked edge. Edges on the
other side do not affect this graph, whose semantics use declared vertices. -/
def Side.closed (c : Side G) : Graph :=
  ⟨G.vertices.filter c.keep, (c.u,c.v) :: G.edges⟩

theorem closed_tour (c : Side G) {p : List ℕ} (hp : IsTour G p) :
    IsTour c.closed (p.filter c.keep) ∧ c.mark ∈ tourEdges (p.filter c.keep) := by
  have hmark := (side_crosses c hp).1
  have hlen := c.enough p hp
  refine ⟨⟨hp.1.filter _, ?_, hlen, ?_⟩,hmark⟩
  · intro v
    simp only [Side.closed,List.mem_filter,hp.2.1 v]
  · have hall : ∀ e ∈ tourEdges (p.filter c.keep), e ∈ c.closed.toSimpleGraph.edgeSet := by
      intro e he
      rcases filtered_edge c.toBoundary hp (le_trans (by decide) hlen) he with h|rfl
      · induction e using Sym2.inductionOn with
        | mk a b =>
          obtain ⟨hne,hxy⟩ := Graph.toSimpleGraph_adj.mp (endpoints hp h).2.2
          rw [SimpleGraph.mem_edgeSet, Graph.toSimpleGraph_adj]
          exact ⟨hne, hxy.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
      · have hne : c.u ≠ c.v := by
          obtain ⟨a,b,t,r,heq⟩ := edge_start (le_trans (by decide) hlen) hmark
          have hne := List.nodup_cons.mp (r.nodup_iff.mp (hp.1.filter c.keep))
          have hne' : a ≠ b := fun he => hne.1 (by simp [he])
          rcases Sym2.eq_iff.mp heq with ⟨h1,h2⟩|⟨h1,h2⟩ <;> grind
        rw [Boundary.mark, SimpleGraph.mem_edgeSet, Graph.toSimpleGraph_adj]
        exact ⟨hne, Or.inl (List.mem_cons_self ..)⟩
    exact (all_edges_iff _ (fun e => e ∈ c.closed.toSimpleGraph.edgeSet)).mp hall


/-- The cut decoder for an arbitrary accepted bit certificate. The result is
a new marked tour on at least one of the two labeled copies. -/
theorem decode_changed (x : Instance) (c d : Side x.val.1)
    (cover : ∀ a ∈ x.val.1.vertices, c.keep a = true ∨ d.keep a = true)
    {w : List Bool} (hw : SMITH_odd x w) :
    ∃ side : Side x.val.1, (side = c ∨ side = d) ∧
      let p := (Graph.decodeVertexList x.val.1.vertices w).filter side.keep
      IsTour side.closed p ∧ side.mark ∈ tourEdges p ∧
      tourEdges p ≠ tourEdges (x.val.2.filter side.keep) := by
  obtain ⟨hp,hne⟩ := hw.2
  have hq := x.property.2
  rcases changed_side c d cover hp hq hne with h|h
  · exact ⟨c, Or.inl rfl, (closed_tour c hp).1, (closed_tour c hp).2, h⟩
  · exact ⟨d, Or.inr rfl, (closed_tour d hp).1, (closed_tour d hp).2, h⟩

end SmithOdd.Cut
