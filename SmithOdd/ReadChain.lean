module
public import SmithOdd.ReadWindow

/-! Iterate the physical read attachment in the order in which the
return path visits the extra occurrences. Each direction may be chosen
independently. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

structure ReadChain where
  ring : ChordRing
  wide : 1 < ring.r
  response : ResponseSpec ring
  isolated : ring.isolated response
  exterior : Bool → Bool → Bool → Window
  ready : ∀ a t x, (exterior a t x).Ready ring.r
  cuts : ∀ a t x, (exterior a t x).Cuts ring

namespace ReadChain

def start : ReadChain where
  ring := ChordRing.base
  wide := by change 1 < 14; decide
  response := ChordRing.baseResponse
  isolated := ChordRing.isolated_base
  exterior := Window.writer
  ready := Window.writer_ready
  cuts := Window.base_cuts

def push (A : ReadChain) (rev : Bool) : ReadChain where
  ring := A.ring.grow rev A.wide
  wide := by change 1 < A.ring.r+6; omega
  response := A.ring.growResponse rev A.wide A.response
  isolated := A.ring.isolated_grow rev A.wide A.response A.isolated
  exterior a t x := (A.exterior a t x).add rev A.ring.r
  ready a t x := (A.exterior a t x).ready_add rev A.ring.many (A.ready a t x)
  cuts a t x := (A.exterior a t x).cuts_add rev A.ring A.wide (A.ready a t x) (A.cuts a t x)
    A.response A.isolated

def build (dirs : List Bool) := dirs.foldl push start

theorem snoc (dirs : List Bool) (rev : Bool) :
    build (dirs ++ [rev]) = (build dirs).push rev := by simp [build]

def signals (n : ℕ) (v : Bool) := (List.range n).flatMap fun j => signal (14+6*j) v

theorem layout (dirs : List Bool) :
    (build dirs).ring.r = 14+6*dirs.length ∧ (build dirs).ring.n = 58+24*dirs.length ∧
    (build dirs).ring.l = 19 ∧
    (∀ a t x, ((build dirs).exterior a t x).width = 38+6*dirs.length) ∧
    (∀ b, (build dirs).response.target b = ChordCore.target (!b) ++ signals dirs.length (!b)) := by
  induction dirs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ => by rw [signals]; exact (List.append_nil _).symm⟩
  | append_singleton L rev ih =>
    obtain ⟨hr,hn,hl,hw,ht⟩ := ih
    rw [snoc,List.length_append,List.length_singleton]
    change (build L).ring.r+6 = _ ∧ (build L).ring.n+24 = _ ∧ (build L).ring.l = _ ∧
      (∀ a t x, ((build L).exterior a t x).width+6 = _) ∧
      (∀ b, (build L).response.target b ++ signal (build L).ring.r (!b) = _)
    refine ⟨by omega,by omega,hl,fun a t x => by have := hw a t x; omega,?_⟩
    intro b
    rw [ht,hr,signals,signals,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc]

theorem covered {D : Scheme} {dirs : List Bool} (A : Site D (build dirs).ring)
    (he : ∀ b, ∃ a t x, A.Presents b ((build dirs).exterior a t x)) :
    A.Covered := by
  intro b
  obtain ⟨a,t,x,h⟩ := he b
  exact ⟨_,A.exposes h,(build dirs).cuts a t x⟩

end ReadChain
end SmithOdd.Hub
