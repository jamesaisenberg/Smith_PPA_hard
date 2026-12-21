module
public import SmithOdd.LeafNames
public import CslibFrontier.Foundations.Data.BitString.WordCount

/-! Executable tests for ordered edges and valid original vertices.
Select a confirmed neighbor by its rank, including repeated suggestions. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity

def edge (a : Input) (u v : Name) := adj a u v && Cslib.BitString.wordLt u v
def alive (a : Input) (u : Name) := adj a u (fstN (a,u)) || adj a u (sndN (a,u))
def neighbor (a : Input) (u : Name) (x : Bool) :=
  if adj a u (fstN (a,u)) && !x then fstN (a,u) else sndN (a,u)

variable {a : Input} {u v : Name}

theorem lt_iff (h : u.length = v.length) :
    Cslib.BitString.wordLt u v = true ↔ u < v := by
  induction u generalizing v with
  | nil => have : v = [] := by simpa using h.symm
           simp [this,Cslib.BitString.wordLt]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have he : Cslib.BitString.wordLt (x :: u) (y :: v) = true ↔
          (x = false ∧ y = true) ∨ (x = y ∧ Cslib.BitString.wordLt u v = true) := by
        simp only [Cslib.BitString.wordLt,List.any_eq_true,List.all_eq_true,
          List.length_cons,List.mem_range, Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
        constructor
        · rintro ⟨_|i,hi,hh,hx,hy⟩
          · exact .inl ⟨hx,hy⟩
          · exact .inr ⟨hh 0 (by omega),i,by omega,fun j hj => hh (j+1) (by omega),hx,hy⟩
        · rintro (⟨rfl,rfl⟩|⟨rfl,i,hi,hh,hx,hy⟩)
          · exact ⟨0,by omega,by simp,rfl,rfl⟩
          refine ⟨i+1,by omega,?_,hx,hy⟩
          rintro (_|j) hj
          · rfl
          · exact hh j (by omega)
      rw [he,List.cons_lt_cons_iff,ih (by simpa using h)]
      cases x <;> cases y <;> simp

theorem edge_iff : edge a u v = true ↔ adj a u v = true ∧ u < v := by
  rw [edge,Bool.and_eq_true]
  exact and_congr_right fun h => lt_iff ((adj_len (adj_symm h)).trans (adj_len h).symm)

theorem alive_iff : alive a u = true ↔ live a u := by
  rw [alive,Bool.or_eq_true]
  constructor
  · rintro (h|h) <;> exact ⟨adj_len (adj_symm h),_,h⟩
  · rintro ⟨_,v,h⟩
    rcases eq_or_eq_of_undirectedEdge h with rfl|rfl <;> tauto

theorem neighbor_rank (h : adj a u v = true) : neighbor a u (rank a u v) = v := by
  rcases eq_or_eq_of_undirectedEdge h with rfl|rfl
  · simp [neighbor,rank,h]
  by_cases he : sndN (a,u) = fstN (a,u)
  · simp [neighbor,rank,he]
  simp [neighbor,rank,he]

end SmithOdd.Undirected.Book
