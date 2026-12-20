module

public import SmithOdd.HubReduction
public import SmithOdd.Ring

/-! A root ring with even child rings attached at distinct odd positions.
Position 0 of a ring is its entry. The root's incoming link starts at s. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity

structure Board where
  children : List ℕ
  size : ℕ → ℕ
  loc : ℕ → ℕ → ℕ
  odd : ∀ j ∈ children, j % 2 = 1
  bound : ∀ j ∈ children, j < size 0
  long : ∀ i ∈ 0 :: children, 6 ≤ size i
  even : ∀ i ∈ 0 :: children, size i % 2 = 0
  inj : ∀ i ∈ 0 :: children, ∀ k < size i, ∀ j ∈ 0 :: children, ∀ l < size j,
    loc i k = loc j l → i = j ∧ k = l

namespace Board

variable (B : Board)

def rings := 0 :: B.children

def pos (i k : ℕ) := 2 * (B.loc i k + 1)

def parent (i : ℕ) := if i = 0 then 0 else B.pos 0 i

def next (i k : ℕ) := if k+1 = B.size i then 0 else k+1

def prev (i k : ℕ) := if k = 0 then B.size i - 1 else k-1

def positions := B.rings.flatMap (fun i => (List.range (B.size i)).map fun k => (i,k))

def point (d : ℕ × ℕ) := B.pos d.1 d.2

def edge (d : ℕ × ℕ) := (B.point d, B.pos d.1 (B.next d.1 d.2))

def link (i : ℕ) := (B.parent i, B.pos i 0)

def core : Graph :=
  ⟨0 :: B.positions.map B.point,B.positions.map B.edge ++ B.rings.map B.link⟩

def free := 0 :: (B.positions.filter (fun d =>
  decide (d.2 ≠ 0) && !(decide (d.1 = 0) && B.children.contains d.2))).map B.point

@[simp] theorem root : 0 ∈ B.rings := List.mem_cons_self

theorem child {i : ℕ} (hi : i ∈ B.children) : i ∈ B.rings := List.mem_cons_of_mem 0 hi

theorem child_ne {i : ℕ} (hi : i ∈ B.children) : i ≠ 0 := by
  have := B.odd _ hi
  omega

@[simp] theorem mem_rings {i : ℕ} : i ∈ B.rings ↔ i = 0 ∨ i ∈ B.children := List.mem_cons

theorem zero_lt {i : ℕ} (hi : i ∈ B.rings) : 0 < B.size i := by
  have := B.long i hi
  omega

@[simp] theorem pos_ne (i k : ℕ) : B.pos i k ≠ 0 := by unfold pos; omega

theorem pos_eq {i k j l : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i)
    (hj : j ∈ B.rings) (hl : l < B.size j) :
    B.pos i k = B.pos j l ↔ i = j ∧ k = l := by
  refine ⟨fun h => B.inj i hi k hk j hj l hl ?_, ?_⟩
  · unfold pos at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem next_lt {i k : ℕ} (hk : k < B.size i) : B.next i k < B.size i := by
  unfold next; split <;> omega

theorem prev_lt {i k : ℕ} (hk : k < B.size i) : B.prev i k < B.size i := by
  unfold prev; split <;> omega

theorem next_prev {i k : ℕ} (hk : k < B.size i) : B.next i (B.prev i k) = k := by
  unfold next prev
  split_ifs <;> omega

theorem prev_next {i k : ℕ} (_hk : k < B.size i) : B.prev i (B.next i k) = k := by
  unfold prev next
  by_cases h : k+1 = B.size i <;> simp [h]
  omega

theorem distinct {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i) :
    B.pos i k ≠ B.pos i (B.prev i k) ∧ B.pos i k ≠ B.pos i (B.next i k) ∧
      B.pos i (B.prev i k) ≠ B.pos i (B.next i k) := by
  have := B.long i hi
  have hp := B.prev_lt hk
  have hn := B.next_lt hk
  simp only [ne_eq,B.pos_eq hi hk hi hp,B.pos_eq hi hk hi hn,B.pos_eq hi hp hi hn,true_and]
  unfold prev next
  split_ifs <;> omega

@[simp] theorem mem_positions {i k : ℕ} : (i,k) ∈ B.positions ↔ i ∈ B.rings ∧ k < B.size i := by
  simp [positions]
  grind

theorem mem_core (x : ℕ) :
    x ∈ B.core.vertices ↔ x = 0 ∨ ∃ i ∈ B.rings, ∃ k < B.size i, x = B.pos i k := by
  simp only [core,List.mem_cons,List.mem_map,Prod.exists,mem_positions,point]
  grind

@[simp] theorem zero_core : 0 ∈ B.core.vertices := List.mem_cons_self

theorem pos_mem {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i) :
    B.pos i k ∈ B.core.vertices :=
  (B.mem_core _).mpr (Or.inr ⟨i,hi,k,hk,rfl⟩)

theorem parent_mem {i : ℕ} (hi : i ∈ B.rings) : B.parent i ∈ B.core.vertices := by
  rcases B.mem_rings.mp hi with rfl|h
  · exact B.zero_core
  · rw [parent,ite_eq_right (B.child_ne h)]
    exact B.pos_mem B.root (B.bound i h)

theorem parent_ne {i j k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i)
    (hj : j ∈ B.rings) :
    B.pos i k = B.parent j ↔ i = 0 ∧ k = j ∧ j ∈ B.children := by
  rcases B.mem_rings.mp hj with rfl|h
  · have hn : 0 ∉ B.children := fun h => B.child_ne h rfl
    simp [parent,hn]
  · simp only [parent,ite_eq_right (B.child_ne h),B.pos_eq hi hk B.root (B.bound _ h),h,and_true]

theorem parent_out {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i) :
    B.pos i k ≠ B.parent i := by
  intro he
  obtain ⟨hz,_,hc⟩ := (B.parent_ne hi hk hi).mp he
  exact B.child_ne hc hz

theorem entry_out {i k : ℕ} (hi : i ∈ B.children) (hk : k < B.size 0) :
    B.pos 0 k ≠ B.pos i 0 := by
  rw [ne_eq,B.pos_eq B.root hk (B.child hi) (B.zero_lt (B.child hi))]
  exact fun h => B.child_ne hi h.1.symm

@[simp] theorem zero_free : 0 ∈ B.free := List.mem_cons_self

theorem free_core {x : ℕ} (hx : x ∈ B.free) : x ∈ B.core.vertices := by
  rcases List.mem_cons.mp hx with rfl|h
  · exact B.zero_core
  obtain ⟨⟨i,k⟩,hh,rfl⟩ := List.mem_map.mp h
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,(List.mem_filter.mp hh).1,rfl⟩)

theorem pos_free {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i) :
    B.pos i k ∈ B.free ↔ k ≠ 0 ∧ ¬(i = 0 ∧ k ∈ B.children) := by
  simp only [free,List.mem_cons,B.pos_ne,false_or,List.mem_map,Prod.exists,List.mem_filter,
    mem_positions,Bool.and_eq_true,decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem,point]
  constructor
  · rintro ⟨j,l,⟨⟨hj,hl⟩,he⟩,heq⟩
    obtain ⟨rfl,rfl⟩ := (B.pos_eq hj hl hi hk).mp heq
    exact he
  · exact fun h => ⟨_,_,⟨⟨hi,hk⟩,h⟩,rfl⟩

theorem has_edge (x y : ℕ) :
    (x,y) ∈ B.core.edges ↔ (∃ i ∈ B.rings, ∃ k < B.size i,
      x = B.pos i k ∧ y = B.pos i (B.next i k)) ∨
      ∃ i ∈ B.rings, x = B.parent i ∧ y = B.pos i 0 := by
  simp only [core,List.mem_append,List.mem_map,Prod.exists,mem_positions,edge,link,point,
    Prod.mk.injEq]
  grind

theorem endpoints {x y : ℕ} (h : (x,y) ∈ B.core.edges) :
    x ∈ B.core.vertices ∧ y ∈ B.core.vertices := by
  rcases (B.has_edge _ _).mp h with ⟨i,hi,k,hk,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
  · exact ⟨B.pos_mem hi hk,B.pos_mem hi (B.next_lt hk)⟩
  · exact ⟨B.parent_mem hi,B.pos_mem hi (B.zero_lt hi)⟩

theorem ring_adj {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i) :
    B.core.toSimpleGraph.Adj (B.pos i k) (B.pos i (B.next i k)) :=
  Graph.toSimpleGraph_adj.mpr ⟨(B.distinct hi hk).2.1,Or.inl
    ((B.has_edge _ _).mpr (Or.inl ⟨i,hi,k,hk,rfl,rfl⟩))⟩

theorem link_adj {i : ℕ} (hi : i ∈ B.rings) :
    B.core.toSimpleGraph.Adj (B.parent i) (B.pos i 0) :=
  Graph.toSimpleGraph_adj.mpr ⟨(B.parent_out hi (B.zero_lt hi)).symm,Or.inl
    ((B.has_edge _ _).mpr (Or.inr ⟨i,hi,rfl,rfl⟩))⟩

theorem zero_adj (y : ℕ) : B.core.toSimpleGraph.Adj 0 y ↔ y = B.pos 0 0 := by
  constructor
  · intro h
    rcases (Graph.toSimpleGraph_adj.mp h).2 with h|h
    · rcases (B.has_edge _ _).mp h with ⟨i,_,k,_,he,_⟩|⟨i,hi,he,rfl⟩
      · exact (B.pos_ne i k he.symm).elim
      unfold parent at he
      split at he
      · subst i; rfl
      · exact (B.pos_ne _ _ he.symm).elim
    · rcases (B.has_edge _ _).mp h with ⟨_,_,_,_,_,he⟩|⟨_,_,_,he⟩ <;>
        exact (B.pos_ne _ _ he.symm).elim
  · rintro rfl
    exact B.link_adj B.root

theorem pos_adj {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i) (y : ℕ) :
    B.core.toSimpleGraph.Adj (B.pos i k) y ↔
      y = B.pos i (B.prev i k) ∨ y = B.pos i (B.next i k) ∨
      (k = 0 ∧ y = B.parent i) ∨ (i = 0 ∧ k ∈ B.children ∧ y = B.pos k 0) := by
  constructor
  · intro h
    rcases (Graph.toSimpleGraph_adj.mp h).2 with h|h
    · rcases (B.has_edge _ _).mp h with ⟨j,hj,l,hl,he,rfl⟩|⟨j,hj,he,rfl⟩
      · obtain ⟨rfl,rfl⟩ := (B.pos_eq hi hk hj hl).mp he
        exact Or.inr (Or.inl rfl)
      · obtain ⟨rfl,rfl,hj⟩ := (B.parent_ne hi hk hj).mp he
        exact Or.inr (Or.inr (Or.inr ⟨rfl,hj,rfl⟩))
    · rcases (B.has_edge _ _).mp h with ⟨j,hj,l,hl,rfl,he⟩|⟨j,hj,rfl,he⟩
      · obtain ⟨rfl,rfl⟩ := (B.pos_eq hi hk hj (B.next_lt hl)).mp he
        exact Or.inl (by rw [B.prev_next hl])
      · obtain ⟨rfl,rfl⟩ := (B.pos_eq hi hk hj (B.zero_lt hj)).mp he
        exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · rintro (rfl|rfl|⟨rfl,rfl⟩|⟨rfl,hc,rfl⟩)
    · simpa only [B.next_prev hk] using (B.ring_adj hi (B.prev_lt hk)).symm
    · exact B.ring_adj hi hk
    · exact (B.link_adj hi).symm
    · have he : B.parent k = B.pos 0 k := ite_eq_right (B.child_ne hc)
      rw [← he]
      exact B.link_adj (B.child hc)

end Board
end SmithOdd.Hub
