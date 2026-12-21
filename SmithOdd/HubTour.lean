module

public import SmithOdd.Cut

/-! Local degrees and omitted edges in a Hamiltonian cycle. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity

def Uses (p : List ℕ) (x y : ℕ) := s(x,y) ∈ tourEdges p

theorem Uses.symm {p : List ℕ} {x y : ℕ} (h : Uses p x y) : Uses p y x := by
  unfold Uses
  rw [Sym2.eq_swap]
  exact h

private theorem around (x a b : ℕ) (t : List ℕ)
    (hn : (x :: a :: (t ++ [b])).Nodup) (y : ℕ) :
    Uses (x :: a :: (t ++ [b])) x y ↔ y = a ∨ y = b := by
  let mid := (a :: t).zip (t ++ [b])
  have hmid : s(x,y) ∉ mid.map (fun e => s(e.1,e.2)) := by
    intro hm
    obtain ⟨⟨u,v⟩,huv,he⟩ := List.mem_map.mp hm
    obtain ⟨hu,hv⟩ := List.of_mem_zip huv
    apply (List.nodup_cons.mp hn).1
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨_,h⟩
    · rw [← h,← List.cons_append]
      exact List.mem_append_left _ hu
    · rw [← h]
      exact List.mem_cons_of_mem _ hv
  have hz : (a :: (t ++ [b])).zip ((t ++ [b]) ++ [x]) = mid ++ [(b,x)] := by
    rw [← List.cons_append, List.zip_append (by simp)]
    rfl
  simp only [Uses,tourEdges,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.cons_append,List.zip_cons_cons,List.mem_toFinset]
  rw [hz]
  simp only [List.map_cons,List.map_append,List.map_nil,List.mem_cons,List.mem_append,
    hmid,List.not_mem_nil,or_false,false_or,Sym2.eq_iff]
  grind

theorem two_neighbors {G : Graph} {p : List ℕ} (hp : IsTour G p) {x : ℕ}
    (hx : x ∈ G.vertices) :
    ∃ a b, a ≠ b ∧ ∀ y, Uses p x y ↔ y = a ∨ y = b := by
  obtain ⟨l,r,h⟩ := List.append_of_mem ((hp.2.1 x).mpr hx)
  have hr : p.IsRotated (x :: (r ++ l)) := by
    rw [h]
    exact List.isRotated_append
  have hn := hr.nodup_iff.mp hp.1
  have hl := hp.2.2.1.trans_eq hr.perm.length_eq
  generalize hy : r ++ l = t at hr hn hl
  cases t with
  | nil => simp at hl
  | cons a t =>
    have hne : t ≠ [] := by intro he; simp [he] at hl
    let b := t.getLast hne
    have he : t = t.dropLast ++ [b] := (List.dropLast_append_getLast hne).symm
    rw [he] at hr hn
    have hab : a ≠ b := by
      intro e
      exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [e])
    refine ⟨a,b,hab,fun y => ?_⟩
    unfold Uses
    rw [Cut.edges_rotated hr]
    exact around _ _ _ _ hn _

theorem unique_other {G : Graph} {p : List ℕ} (hp : IsTour G p) {x s : ℕ}
    (h : Uses p x s) : ∃ a, a ≠ s ∧ ∀ y, Uses p x y ↔ y = s ∨ y = a := by
  obtain ⟨a,b,hab,hxy⟩ := two_neighbors hp ((hp.2.1 _).mp (Cut.endpoints hp h).1)
  rcases (hxy s).mp h with rfl|rfl
  · exact ⟨_,hab.symm,hxy⟩
  · exact ⟨_,hab,fun y => (hxy y).trans or_comm⟩

def neighborhood (G : Graph) (x : ℕ) :=
  G.vertices.toFinset.filter fun y => G.adjBool x y

@[simp] theorem mem_neighborhood {G : Graph} {x y : ℕ} :
    y ∈ neighborhood G x ↔ y ∈ G.vertices ∧ G.toSimpleGraph.Adj x y := by
  simp [neighborhood]

theorem neighborhood_degree (G : Graph) {x : ℕ} (hx : x ∈ G.vertices) :
    (neighborhood G x).card = G.induced.degree ⟨x,hx⟩ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq_comm]
  refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    exact mem_neighborhood.mpr ⟨v.property,(SimpleGraph.mem_neighborFinset G.induced ⟨x,hx⟩ _).mp hv⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hy,hadj⟩ := mem_neighborhood.mp hy
    exact ⟨⟨y,hy⟩,(SimpleGraph.mem_neighborFinset G.induced ⟨x,hx⟩ _).mpr hadj,rfl⟩

theorem used_neighbor {G : Graph} {p : List ℕ} (hp : IsTour G p) {x y : ℕ} (h : Uses p x y) :
    y ∈ neighborhood G x :=
  mem_neighborhood.mpr ⟨(hp.2.1 y).mp (Cut.endpoints hp h).2.1,(Cut.endpoints hp h).2.2⟩

theorem unique_omitted {G : Graph} {p : List ℕ} (hp : IsTour G p) {x : ℕ}
    (hx : x ∈ G.vertices) (hcard : (neighborhood G x).card = 3) :
    ∃! y, y ∈ neighborhood G x ∧ ¬Uses p x y := by
  obtain ⟨a,b,hab,huse⟩ := two_neighbors hp hx
  have hsub : ({a,b} : Finset ℕ) ⊆ neighborhood G x := by
    intro y hy
    exact used_neighbor hp ((huse y).mpr (by simpa using hy))
  have hsz : ((neighborhood G x) \ {a,b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub,hcard]
    simp [hab]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hsz
  have hiff (z : ℕ) : z ∈ neighborhood G x ∧ ¬Uses p x z ↔ z = y := by
    rw [← Finset.mem_singleton,← hy,Finset.mem_sdiff,huse]
    simp
  exact ⟨y,(hiff y).mpr rfl,fun z hz => (hiff z).mp hz⟩

end SmithOdd.Hub
