module

public import Dimensions

@[expose] public section

/-! Explicit core of the simplified graph. Remove exactly the closing
edge of row zero. The incoming edge of this row is the first path edge,
and every nonzero row receives its own chord. -/
namespace SmithOdd.Short.Geometry
open Cslib.Complexity Hub

structure Frame where
  S : Shape
  clear : S.size 0 - 1 ∉ S.children
  room : ∀ i ∈ S.children, 34 ≤ S.size i

def frame (M : Networks) (z : Undirected.Known) : Frame where
  S := shape M z
  clear := by
    intro hm
    obtain ⟨i,hi,he⟩ := (marker_iff M z _).mp hm
    change mark M z i = R M z - 1 at he
    have := (mark_bound M z hi).2
    omega
  room a ha := by
    obtain ⟨i,hi,rfl⟩ := (marker_iff M z _).mp ha
    change 34 ≤ extent M z (mark M z i)
    rw [child_size M z hi,n]; omega

namespace Frame
variable (F : Frame)

abbrev B := F.S.board
def endSlot := F.B.size 0 - 1
def first := F.B.pos 0 0
def last := F.B.pos 0 F.endSlot
def chord (i : ℕ) := (F.B.pos i 11,F.B.pos i 17)
def chords := F.B.children.map F.chord
def core : Graph :=
  ⟨F.B.core.vertices,F.B.core.edges.filter (fun e => decide (e ≠ (F.last,F.first))) ++ F.chords⟩

theorem end_lt : F.endSlot < F.B.size 0 := by
  have := F.B.zero_lt F.B.root; unfold endSlot; omega
theorem end_pos : 0 < F.endSlot := by
  have := F.B.long _ F.B.root; unfold endSlot; omega
theorem first_mem : F.first ∈ F.B.core.vertices := F.B.pos_mem F.B.root (F.B.zero_lt F.B.root)
theorem last_mem : F.last ∈ F.B.core.vertices := F.B.pos_mem F.B.root F.end_lt
theorem ends_ne : F.first ≠ F.last := by
  intro h; exact F.end_pos.ne ((F.B.pos_eq F.B.root (F.B.zero_lt F.B.root)
    F.B.root F.end_lt).mp h).2
theorem first_busy : F.first ∉ F.B.free :=
  fun h => ((F.B.pos_free F.B.root (F.B.zero_lt F.B.root)).mp h).1 rfl
theorem last_free : F.last ∈ F.B.free :=
  (F.B.pos_free F.B.root F.end_lt).mpr ⟨F.end_pos.ne',fun h => F.clear h.2⟩

theorem lt17 {i : ℕ} (hi : i ∈ F.B.children) : 17 < F.B.size i :=
  lt_of_lt_of_le (by decide : 17 < 34) (F.room _ hi)
theorem lt11 {i : ℕ} (hi : i ∈ F.B.children) : 11 < F.B.size i :=
  lt_trans (by decide : 11 < 17) (F.lt17 hi)
theorem tip_free {i k : ℕ} (hi : i ∈ F.B.children) (hk : k = 11 ∨ k = 17) :
    F.B.pos i k ∈ F.B.free := by
  have := F.lt17 hi
  exact (F.B.pos_free (F.B.child hi) (by omega : k < F.B.size i)).mpr
    ⟨by omega,fun h => F.B.child_ne hi h.1⟩

theorem chord_ne {i : ℕ} (hi : i ∈ F.B.children) :
    F.B.pos i 11 ≠ F.B.pos i 17 := by
  rw [ne_eq,F.B.pos_eq (F.B.child hi) (F.lt11 hi) (F.B.child hi) (F.lt17 hi)]
  simp

theorem no_chord {i : ℕ} (hi : i ∈ F.B.children) :
    ¬ F.B.core.toSimpleGraph.Adj (F.B.pos i 11) (F.B.pos i 17) := by
  have hl := F.lt11 hi
  have hr := F.lt17 hi
  have hc := F.B.child hi
  rw [F.B.pos_adj hc hl,F.B.pos_eq hc hr hc (F.B.prev_lt hl),
    F.B.pos_eq hc hr hc (F.B.next_lt hl)]
  simp [Board.prev,Board.next,F.B.child_ne hi,show 12 ≠ F.B.size i by omega]

def Tip (x : ℕ) := ∃ i ∈ F.B.children, x = F.B.pos i 11 ∨ x = F.B.pos i 17
def tipList := F.B.children.flatMap fun i => [F.B.pos i 11,F.B.pos i 17]
theorem mem_tip (x : ℕ) : x ∈ F.tipList ↔ F.Tip x := by simp [tipList,Tip]

theorem is_free {x : ℕ} (h : F.Tip x) : x ∈ F.B.free := by
  obtain ⟨i,hi,rfl|rfl⟩ := h
  · exact F.tip_free hi (.inl rfl)
  · exact F.tip_free hi (.inr rfl)

theorem root_clear {k : ℕ} (hk : k < F.B.size 0) : ¬ F.Tip (F.B.pos 0 k) := by
  rintro ⟨i,hi,h|h⟩
  · exact F.B.child_ne hi ((F.B.pos_eq F.B.root hk (F.B.child hi) (F.lt11 hi)).mp h).1.symm
  · exact F.B.child_ne hi ((F.B.pos_eq F.B.root hk (F.B.child hi) (F.lt17 hi)).mp h).1.symm

theorem no_seam_rev : (F.first,F.last) ∉ F.B.core.edges := by
  intro hm
  rcases (F.B.has_edge _ _).mp hm with ⟨i,hi,k,hk,ha,hb⟩|⟨i,hi,ha,_⟩
  · obtain ⟨rfl,rfl⟩ := (F.B.pos_eq F.B.root (F.B.zero_lt F.B.root) hi hk).mp ha
    have he := ((F.B.pos_eq F.B.root F.end_lt F.B.root (F.B.next_lt hk)).mp hb).2
    have := F.B.long _ F.B.root
    unfold endSlot Board.next at he; split at he <;> omega
  · exact F.B.child_ne ((F.B.parent_ne F.B.root (F.B.zero_lt F.B.root) hi).mp ha).2.2
      ((F.B.parent_ne F.B.root (F.B.zero_lt F.B.root) hi).mp ha).2.1.symm

theorem seam : F.B.core.toSimpleGraph.Adj F.last F.first := by
  have h := F.B.ring_adj F.B.root F.end_lt
  have he : F.B.next 0 F.endSlot = 0 := by
    have := F.B.zero_lt F.B.root
    unfold Board.next endSlot; rw [ite_eq_left (by omega)]
  rw [he] at h; exact h

theorem edge (x y : ℕ) : (x,y) ∈ F.core.edges ↔
    ((x,y) ∈ F.B.core.edges ∧ (x,y) ≠ (F.last,F.first)) ∨
    ∃ i ∈ F.B.children, x = F.B.pos i 11 ∧ y = F.B.pos i 17 := by
  simp only [core,List.mem_append,List.mem_filter,decide_eq_true_eq,chords,List.mem_map,
    chord,Prod.mk.injEq]
  grind

theorem endpoints {x y : ℕ} (h : (x,y) ∈ F.core.edges) :
    x ∈ F.core.vertices ∧ y ∈ F.core.vertices := by
  rcases (F.edge _ _).mp h with ⟨h,_⟩|⟨i,hi,rfl,rfl⟩
  · exact F.B.endpoints h
  · exact ⟨F.B.pos_mem (F.B.child hi) (F.lt11 hi),F.B.pos_mem (F.B.child hi) (F.lt17 hi)⟩

def Seam (x y : ℕ) := (x = F.last ∧ y = F.first) ∨ (y = F.last ∧ x = F.first)
def Chord (x y : ℕ) := ∃ i ∈ F.B.children,
  (x = F.B.pos i 11 ∧ y = F.B.pos i 17) ∨ (y = F.B.pos i 11 ∧ x = F.B.pos i 17)

theorem adj (x y : ℕ) : F.core.toSimpleGraph.Adj x y ↔
    (F.B.core.toSimpleGraph.Adj x y ∧ ¬ F.Seam x y) ∨ F.Chord x y := by
  simp only [Graph.toSimpleGraph_adj,F.edge,ne_eq,Prod.mk.injEq,Seam,Chord]
  have h := F.no_seam_rev
  have hn (i) (hi : i ∈ F.B.children) := F.chord_ne hi
  grind

theorem neigh (x y : ℕ) : y ∈ neighborhood F.core x ↔ F.core.toSimpleGraph.Adj x y := by
  rw [mem_neighborhood]
  refine and_iff_right_of_imp ?_
  intro ha
  rcases (Graph.toSimpleGraph_adj.mp ha).2 with h|h
  · exact (F.endpoints h).2
  · exact (F.endpoints h).1

end Frame
end SmithOdd.Short.Geometry
