module
public import SmithOdd.HubProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Compact numbering. Ring slots are enumerated once in ring order,
with each index fitting in the total number of slots. -/
@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Double

namespace Board

variable {B : Board}

theorem positions_nd (h : B.children.Nodup) : B.positions.Nodup := by
  have hr : B.rings.Nodup := List.nodup_cons.mpr ⟨fun hc => B.child_ne hc rfl,h⟩
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact List.Nodup.map (fun _ _ he => (Prod.mk.inj he).2) List.nodup_range
  · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp hr)
    intro i j hn
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,_,he⟩ := List.mem_map.mp hq
    exact hn (Prod.mk.inj he).1.symm

theorem point_inj {x y : ℕ × ℕ} (hx : x ∈ B.positions) (hy : y ∈ B.positions)
    (he : B.point x = B.point y) : x = y := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := y
  obtain ⟨hi,hk⟩ := B.mem_positions.mp hx
  obtain ⟨hj,hl⟩ := B.mem_positions.mp hy
  obtain ⟨rfl,rfl⟩ := (B.pos_eq hi hk hj hl).mp he
  rfl

theorem free_nd (h : B.children.Nodup) : B.free.Nodup := by
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro hm
    obtain ⟨⟨i,k⟩,_,he⟩ := List.mem_map.mp hm
    exact B.pos_ne i k he
  · exact List.Nodup.map_on (fun _ hx _ hy => point_inj
      (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1) ((positions_nd h).filter _)

end Board

structure Shape where
  children : List ℕ
  size : ℕ → ℕ
  odd : ∀ j ∈ children, j % 2 = 1
  bound : ∀ j ∈ children, j < size 0
  long : ∀ i ∈ 0 :: children, 6 ≤ size i
  even : ∀ i ∈ 0 :: children, size i % 2 = 0
  nodup : children.Nodup

namespace Shape

variable (S : Shape)

def slots := (0 :: S.children).flatMap (fun i => (List.range (S.size i)).map fun k => (i,k))

theorem slot_mem {i k : ℕ} (hi : i ∈ 0 :: S.children) (hk : k < S.size i) :
    (i,k) ∈ S.slots :=
  List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩

def board : Board where
  children := S.children
  size := S.size
  loc i k := S.slots.idxOf (i,k)
  odd := S.odd
  bound := S.bound
  long := S.long
  even := S.even
  inj _ hi _ hk _ _ _ _ h := Prod.mk.inj ((List.idxOf_inj (S.slot_mem hi hk)).mp h)

theorem bound_pos {i k : ℕ} (hi : i ∈ S.board.rings) (hk : k < S.size i) :
    S.board.pos i k ≤ 2 * S.slots.length := by
  have he : S.slots.idxOf (i,k) < S.slots.length := List.idxOf_lt_length_iff.mpr (S.slot_mem hi hk)
  exact Nat.mul_le_mul_left 2 he

theorem bound_free {x : ℕ} (hx : x ∈ S.board.free) : x ≤ 2 * S.slots.length := by
  rcases (S.board.mem_core _).mp (S.board.free_core hx) with rfl|⟨i,hi,k,hk,rfl⟩
  · exact Nat.zero_le _
  · exact S.bound_pos hi hk

theorem free_nd : S.board.free.Nodup := Board.free_nd S.nodup

variable {α : Type} {enc : α ↪ List Bool} {F : α → Shape}

structure Poly (enc : α ↪ List Bool) (F : α → Shape) : Prop where
  children : ComputableInPolyTime (fun x => (F x).children) enc encTour
  size : ComputableInPolyTime (fun z : α × ℕ => (F z.1).size z.2) (encProd enc encNat) encUnary

theorem Poly.slots (h : Shape.Poly enc F) :
    ComputableInPolyTime (fun x => (F x).slots) enc encEdgeList := by
  have hc := h.children
  have hr : ComputableInPolyTime List.range encUnary encTour := by
    simpa [Function.comp_def] using (ComputableInPolyTime.map unary_to_binary).comp ComputableInPolyTime.range
  unfold Shape.slots
  have hs : ComputableInPolyTime (fun x => 0 :: (F x).children) enc encTour := by fun_prop
  apply flatMapWithInput hs
  apply mapWithInput (hr.comp h.size)
  exact ((ComputableInPolyTime.snd enc encNat).comp (.fst _ _)).prod (.snd _ _)

theorem Poly.sized (h : Shape.Poly enc F) : Sized enc (fun x => (F x).board) := by
  refine ⟨h.children,h.size,?_⟩
  exact unary_to_binary.comp (idxOfWithInput (h.slots.comp (.fst _ _)) (.snd _ _))

end Shape
end SmithOdd.Hub
