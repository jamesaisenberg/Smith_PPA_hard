module

public import SmithOdd.HubGraph
public import SmithOdd.Double
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Polynomial-time traversal of a selected Hamiltonian cycle. The step
extends the front of a list, avoiding the edge just traversed. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Double

theorem first_unique {l : List ℕ} {a : ℕ} (ha : a ∈ l) (he : ∀ x ∈ l, x = a) :
    l.getD 0 0 = a := by
  cases l with
  | nil => simp at ha
  | cons x t => exact he x List.mem_cons_self

namespace Walk

/-- Choose the neighbor of x other than y. -/
def other (G : Graph) (x y : ℕ) : ℕ :=
  (G.vertices.filter (fun z => G.adjBool x z && decide (z ≠ y))).getD 0 0

def step (G : Graph) (l : List ℕ) : List ℕ :=
  other G (l.getD 0 0) (l.getD 1 0) :: l

def traverse (G : Graph) (u v : ℕ) : List ℕ :=
  (step G)^[G.distinctVertices.length - 2] [other G v u,v]

variable {G : Graph} {M : Marked} {p : List ℕ}

/-- G has the vertex labels of M, and its edges are exactly those of p. -/
structure Selection (G : Graph) (M : Marked) (p : List ℕ) : Prop where
  route : M.Route p
  mark : Uses p M.u M.v
  vertices : G.vertices = M.graph.vertices
  edges : ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.toSimpleGraph.Adj x y ↔ Uses p x y

theorem Selection.other_eq (h : Selection G M p) {x y z : ℕ} (hxy : Uses p x y)
    (hxz : Uses p x z) (hne : z ≠ y) : other G x y = z := by
  have hp := h.route.original
  have hx : x ∈ G.vertices := by rw [h.vertices]; exact (hp.2.1 _).mp (Cut.endpoints hp hxy).1
  have hz : z ∈ G.vertices := by rw [h.vertices]; exact (hp.2.1 _).mp (Cut.endpoints hp hxz).2.1
  apply first_unique
  · simp [hz,h.edges _ hx _ hz,hxz,hne]
  · intro w hw
    obtain ⟨hw,hb⟩ := List.mem_filter.mp hw
    simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq] at hb
    obtain ⟨a,_,ha⟩ := unique_other hp hxy
    exact (((ha w).mp ((h.edges x hx w hw).mp hb.1)).resolve_left hb.2).trans
      (((ha z).mp hxz).resolve_left hne).symm

private theorem Selection.extend (h : Selection G M p) (l : List ℕ) (x y : ℕ)
    (hc : (l ++ [x,y]).IsChain (Uses p)) (hn : (l ++ [x,y]).Nodup) :
    (step G)^[l.length] [x,y] = l ++ [x,y] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply', ih hc.tail (List.nodup_cons.mp hn).2]
    have haux (b c : ℕ) (t : List ℕ) (hbc : (a :: b :: c :: t).IsChain (Uses p))
        (hnd : (a :: b :: c :: t).Nodup) :
        step G (b :: c :: t) = a :: b :: c :: t := by
      have hne : a ≠ c := fun he => (List.nodup_cons.mp hnd).1 (by simp [he])
      have he := h.other_eq (List.isChain_cons_cons.mp hbc).2.rel hbc.rel.symm hne
      simp only [step,List.getD_cons_succ,List.getD_cons_zero,he]
    match l with
    | [] => exact haux x y [] hc hn
    | [b] => exact haux b x [y] hc hn
    | b :: c :: t => exact haux b c (t ++ [x,y]) hc hn

private theorem chain_uses (l : List ℕ) : l.IsChain (Uses l) := by
  have hc : (l : Cycle ℕ).Chain (Uses l) :=
    (Cut.all_edges_iff l (fun e => e ∈ tourEdges l)).mp (fun _ he => he)
  cases l with
  | nil => simp
  | cons a l =>
    rw [Cycle.chain_coe_cons, ← List.cons_append] at hc
    exact hc.left_of_append

theorem Selection.traverse_eq (h : Selection G M p) : traverse G M.u M.v = p := by
  have hp := h.route.original
  have hperm : G.distinctVertices.Perm p := by
    apply (List.perm_ext_iff_of_nodup G.nodup_distinctVertices hp.1).mpr
    intro x
    rw [Graph.mem_distinctVertices,h.vertices,hp.2.1]
  have hvu : Uses p M.v M.u := by
    apply Uses.symm
    exact h.mark
  obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp h.route.ends
  induction t using List.reverseRecOn with
  | nil =>
    have he := hp.2.2.1
    simp [ht] at he
  | append_singleton l a _ =>
    simp only [List.append_assoc,List.singleton_append] at ht
    have hc : (l ++ [a,M.v]).IsChain (Uses p) := by
      rw [← ht]
      exact chain_uses p
    have hn : (l ++ [a,M.v]).Nodup := ht ▸ hp.1
    have ha : a ≠ M.u := by
      have hh := h.route.begins
      rw [ht] at hh
      cases l with
      | nil =>
        have he := hp.2.2.1
        simp [ht] at he
      | cons b t =>
        simp only [List.cons_append,List.head?_cons,Option.some.injEq] at hh
        exact fun hne => (List.nodup_cons.mp hn).1 (by simp [hh,hne])
    have he := h.other_eq hvu (List.isChain_pair.mp hc.right_of_append).symm ha
    unfold traverse
    rw [hperm.length_eq,ht,he,List.length_append]
    simpa using h.extend l a M.v hc hn


theorem Selection.of_tour (hp : IsTour M.graph p) (hm : M.mark ∈ tourEdges p)
    (hv : G.vertices = M.graph.vertices)
    (he : ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.toSimpleGraph.Adj x y ↔ Uses p x y) :
    M.Route (traverse G M.u M.v) ∧ tourEdges (traverse G M.u M.v) = tourEdges p := by
  obtain ⟨q,hq,heq⟩ := M.exists_route hp hm
  have h : Selection G M q := by
    refine ⟨hq,?_,hv,?_⟩
    · unfold Uses
      rw [heq]
      exact hm
    · intro x hx y hy
      rw [he _ hx _ hy]
      unfold Uses
      rw [heq]
  rw [h.traverse_eq]
  exact ⟨hq,heq⟩

variable {α : Type} {enc : α ↪ List Bool}

@[fun_prop] theorem other_poly {H : α → Graph} {x y : α → ℕ}
    (hg : ComputableInPolyTime H enc encGraph) (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => other (H a) (x a) (y a)) enc encNat := by
  unfold other
  fun_prop

theorem step_growth (G : Graph) (l : List ℕ) :
    (encTour (step G l)).length ≤ (encTour l).length + ((encTour G.vertices).length + 1) := by
  have he (x y : ℕ) : other G x y ∈ G.vertices ∨ other G x y = 0 := by
    unfold other
    cases hh : G.vertices.filter (fun z => G.adjBool x z && decide (z ≠ y)) with
    | nil => exact Or.inr rfl
    | cons z t =>
      have hz : z ∈ G.vertices.filter (fun z => G.adjBool x z && decide (z ≠ y)) := by
        rw [hh]; exact List.mem_cons_self
      exact Or.inl (List.mem_filter.mp hz).1
  unfold step encTour
  rw [encList_cons,List.length_append,length_delimit]
  rcases he (l.getD 0 0) (l.getD 1 0) with hm|hz
  · obtain ⟨ll,rr,heq⟩ := List.mem_iff_append.mp hm
    have hb := congrArg (fun t => (encList encNat t).length) heq
    simp only [encList_append,encList_cons,List.length_append,length_delimit] at hb
    omega
  · rw [hz]
    have he0 : (encNat 0).length = 0 := by rfl
    omega

@[fun_prop] theorem traverse_poly {H : α → Graph} {u v : α → ℕ}
    (hg : ComputableInPolyTime H enc encGraph) (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => traverse (H a) (u a) (v a)) enc encTour := by
  have hvs : ComputableInPolyTime (fun a => (H a).vertices) enc encTour := by fun_prop
  refine iterateWithInput_of_bounded_growth (count := fun a => (H a).distinctVertices.length - 2)
    (init := fun a => [other (H a) (v a) (u a),v a]) (step := fun a => step (H a))
    (growth := fun a => (encTour (H a).vertices).length + 1) ?_ ?_ ?_
    ⟨hvs.polyBounded_length.add (.const 1), fun a l => step_growth (H a) l⟩
  · exact ((length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hg)).unary_sub'
        (.const 2)
  · fun_prop
  · unfold step
    fun_prop

end Walk
end SmithOdd.Hub
