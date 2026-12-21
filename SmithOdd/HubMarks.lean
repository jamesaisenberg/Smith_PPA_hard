module
public import SmithOdd.HubWiring

/-! Read and write the omitted horizontal and link edges on a board. -/
@[expose] public section

namespace SmithOdd.Hub
open Cslib.Complexity

structure Marks where
  bit : ℕ → ℕ → Bool
  link : ℕ → Bool

namespace Board

variable (B : Board)

def write (a : ℕ) (t : Marks) : Code :=
  (Paired.port a, (B.positions.filter (fun d => t.bit d.1 d.2)).map B.edge ++
                  (B.rings.filter t.link).map B.link)

def read (d : Code) : Marks :=
  let G := Graph.mk [] d.2
  ⟨fun i k => G.adjBool (B.pos i k) (B.pos i (B.next i k)),
   fun i => G.adjBool (B.parent i) (B.pos i 0)⟩

/-- Markings of an undirected edge set, independent of encoding. -/
structure Records (t : Marks) (m : ℕ → ℕ → Prop) : Prop where
  internal : ∀ {x y}, m x y → B.core.toSimpleGraph.Adj x y
  symm : ∀ {x y}, m x y → m y x
  horiz : ∀ i ∈ B.rings, ∀ k < B.size i,
    m (B.pos i k) (B.pos i (B.next i k)) ↔ t.bit i k = true
  vert : ∀ i ∈ B.rings, m (B.parent i) (B.pos i 0) ↔ t.link i = true

theorem records_read (d : Code)
    (hs : ∀ {x y}, (state d).missing x y → B.core.toSimpleGraph.Adj x y) :
    B.Records (B.read d) (state d).missing := by
  refine ⟨hs,fun h => SimpleGraph.Adj.symm (G := (Graph.mk [] d.2).toSimpleGraph) h,?_,?_⟩
  · exact fun _ _ _ _ => (Graph.adjBool_eq_true_iff _ _ _).symm
  · exact fun _ _ => (Graph.adjBool_eq_true_iff _ _ _).symm

theorem write_mem (a : ℕ) (t : Marks) (x y : ℕ) :
    (x,y) ∈ (B.write a t).2 ↔ (∃ i ∈ B.rings, ∃ k < B.size i,
      x = B.pos i k ∧ y = B.pos i (B.next i k) ∧ t.bit i k = true) ∨
      ∃ i ∈ B.rings, x = B.parent i ∧ y = B.pos i 0 ∧ t.link i = true := by
  simp only [write,List.mem_append,List.mem_map,Prod.exists,mem_positions,edge,link,point,
    Prod.mk.injEq,List.mem_filter]
  grind

theorem write_sub (a : ℕ) (t : Marks) {x y : ℕ} (h : (x,y) ∈ (B.write a t).2) :
    (x,y) ∈ B.core.edges := by
  rw [B.has_edge]
  rcases (B.write_mem a t _ _).mp h with ⟨i,hi,k,hk,hx,hy,_⟩|⟨i,hi,hx,hy,_⟩
  · exact Or.inl ⟨i,hi,k,hk,hx,hy⟩
  · exact Or.inr ⟨i,hi,hx,hy⟩

theorem link_not_horiz {i j k l : ℕ} (hi : i ∈ B.rings)
    (hj : j ∈ B.rings) (hk : k < B.size j) (hl : l < B.size j)
    (h : B.parent i = B.pos j k) (h' : B.pos i 0 = B.pos j l) : False := by
  obtain ⟨rfl,_⟩ := (B.pos_eq hi (B.zero_lt hi) hj hl).mp h'
  exact B.parent_out hi hk h.symm

theorem link_forward {i j : ℕ} (hi : i ∈ B.rings) (hj : j ∈ B.rings)
    (h : B.parent i = B.pos j 0) : False := by
  obtain ⟨_,he,hc⟩ := (B.parent_ne hj (B.zero_lt hj) hi).mp h.symm
  exact B.child_ne hc he.symm

theorem records_write (a : ℕ) (t : Marks) : B.Records t (state (B.write a t)).missing := by
  refine ⟨?_,fun h => SimpleGraph.Adj.symm (G := (Graph.mk [] (B.write a t).2).toSimpleGraph) h,?_,?_⟩
  · intro x y h
    obtain ⟨hne,hh⟩ := Graph.toSimpleGraph_adj.mp h
    exact Graph.toSimpleGraph_adj.mpr ⟨hne,hh.imp (B.write_sub a t) (B.write_sub a t)⟩
  · intro i hi k hk
    change (Graph.mk [] (B.write a t).2).toSimpleGraph.Adj _ _ ↔ _
    rw [Graph.toSimpleGraph_adj]
    constructor
    · rintro ⟨_,h|h⟩
      · rcases (B.write_mem a t _ _).mp h with ⟨j,hj,l,hl,hx,_,hh⟩|⟨j,hj,hx,hy,_⟩
        · obtain ⟨rfl,rfl⟩ := (B.pos_eq hi hk hj hl).mp hx
          exact hh
        · exact (B.link_not_horiz hj hi hk (B.next_lt hk) hx.symm hy.symm).elim
      · rcases (B.write_mem a t _ _).mp h with ⟨j,hj,l,hl,hx,hy,_⟩|⟨j,hj,hx,hy,_⟩
        · obtain ⟨rfl,rfl⟩ := (B.pos_eq hi (B.next_lt hk) hj hl).mp hx
          have he := (B.distinct hi (B.next_lt hk)).2.2
          rw [B.prev_next hk] at he
          exact (he hy).elim
        · exact (B.link_not_horiz hj hi (B.next_lt hk) hk hx.symm hy.symm).elim
    · exact fun hh => ⟨(B.ring_adj hi hk).ne,Or.inl ((B.write_mem a t _ _).mpr
        (Or.inl ⟨i,hi,k,hk,rfl,rfl,hh⟩))⟩
  · intro i hi
    change (Graph.mk [] (B.write a t).2).toSimpleGraph.Adj _ _ ↔ _
    rw [Graph.toSimpleGraph_adj]
    constructor
    · rintro ⟨_,h|h⟩
      · rcases (B.write_mem a t _ _).mp h with ⟨j,hj,l,hl,hx,hy,_⟩|⟨j,hj,_,hy,hh⟩
        · exact (B.link_not_horiz hi hj hl (B.next_lt hl) hx hy).elim
        · obtain ⟨rfl,_⟩ := (B.pos_eq hi (B.zero_lt hi) hj (B.zero_lt hj)).mp hy
          exact hh
      · rcases (B.write_mem a t _ _).mp h with ⟨j,hj,l,hl,hx,hy,_⟩|⟨j,hj,hx,_,_⟩
        · exact (B.link_not_horiz hi hj (B.next_lt hl) hl hy hx).elim
        · exact (B.link_forward hj hi hx.symm).elim
    · exact fun hh => ⟨(B.link_adj hi).ne,Or.inl ((B.write_mem a t _ _).mpr
        (Or.inr ⟨i,hi,rfl,rfl,hh⟩))⟩

variable {B} {t u : Marks} {m n : ℕ → ℕ → Prop}

theorem Records.endpoints (h : B.Records t m) {x y : ℕ} (he : m x y) :
    x ∈ B.core.vertices ∧ y ∈ B.core.vertices := by
  rcases (Graph.toSimpleGraph_adj.mp (h.internal he)).2 with hxy|hyx
  · exact B.endpoints hxy
  · exact (B.endpoints hyx).symm

theorem Records.sub (h : B.Records t m) (h' : B.Records u n)
    (ho : ∀ i ∈ B.rings, ∀ k < B.size i, t.bit i k = u.bit i k)
    (hl : ∀ i ∈ B.rings, t.link i = u.link i) {x y : ℕ} (hxy : m x y) : n x y := by
  have step {x y : ℕ} (hm : m x y) (he : (x,y) ∈ B.core.edges) : n x y := by
    rcases (B.has_edge _ _).mp he with ⟨i,hi,k,hk,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
    · rw [h'.horiz _ hi _ hk, ← ho _ hi _ hk]
      exact (h.horiz _ hi _ hk).mp hm
    · rw [h'.vert _ hi, ← hl _ hi]
      exact (h.vert _ hi).mp hm
  rcases (Graph.toSimpleGraph_adj.mp (h.internal hxy)).2 with he|he
  · exact step hxy he
  · exact h'.symm (step (h.symm hxy) he)

theorem Records.equal (h : B.Records t m) (h' : B.Records u n)
    (ho : ∀ i ∈ B.rings, ∀ k < B.size i, t.bit i k = u.bit i k)
    (hl : ∀ i ∈ B.rings, t.link i = u.link i) : m = n := by
  funext x y
  exact propext ⟨h.sub h' ho hl,h'.sub h (fun i hi k hk => (ho i hi k hk).symm)
    (fun i hi => (hl i hi).symm)⟩

end Board
end SmithOdd.Hub
