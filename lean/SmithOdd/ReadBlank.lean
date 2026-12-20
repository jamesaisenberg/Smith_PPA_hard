module
public import SmithOdd.ReadRoute

/-! The four signals use only three controls. Check the fixed part of the
writer and its return once, independently of all stored bits. -/
@[expose] public section
namespace SmithOdd.Hub.ReadChain.Diagram
open Network Pairing

def blank : Diagram :=
  ⟨[(3,4),(9,19),(23,8),(18,22),(28,29),(17,14),(24,15),(16,25),
    (10,1),(2,11),(6,7),(12,13),(20,21),(26,27),(36,37),
    (13,14),(27,28),(35,36)],37,38⟩

def inputs (a t x : Bool) := signal 1 t ++ signal 7 x ++ signal 15 a ++ signal 29 a

def skeleton (dirs : List Bool) := dirs.foldl push blank

theorem start_eq (a t x : Bool) : (initial a t x).pairs = blank.pairs ++ inputs a t x := by
  cases a <;> cases t <;> cases x <;> decide +kernel

theorem partition (dirs : List Bool) (a t x : Bool) :
    (draw dirs a t x).size = (skeleton dirs).size ∧
    (draw dirs a t x).last = (skeleton dirs).last ∧
    ∀ e, e ∈ (draw dirs a t x).pairs ↔ e ∈ (skeleton dirs).pairs ∨ e ∈ inputs a t x := by
  induction dirs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,fun e => by change e ∈ (initial a t x).pairs ↔ _; rw [start_eq]; exact List.mem_append⟩
  | append_singleton L d ih =>
    have hd : draw (L ++ [d]) a t x = (draw L a t x).push d := by simp [draw]
    have hs : skeleton (L ++ [d]) = (skeleton L).push d := by simp [skeleton]
    rw [hd,hs]
    simp only [push,ih.1,ih.2.1,List.mem_append,ih.2.2]
    exact ⟨trivial,trivial,fun _ => by tauto⟩

theorem test (dirs : List Bool) (a t x : Bool) (e : Wire) :
    e ∈ (draw dirs a t x).wires ↔ e ∈ (skeleton dirs).wires ∨ e ∈ inputs a t x := by
  obtain ⟨_,hl,hp⟩ := partition dirs a t x
  simp only [wires,List.mem_cons,hl,hp,or_assoc]

end SmithOdd.Hub.ReadChain.Diagram
