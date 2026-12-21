module

public import SmithOdd.LeafReads
public import SmithOdd.ReturnProof

@[expose] public section

/-! The concrete scheduled family, with the marked selector and
the public slot verified for every normalized LEAF input. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Hub

variable (M : Books) (z : Known)

theorem route_ok : (readPlan M z).Route
    (ReturnPath.projection (N M z) (physicalRows M z) (Y M z)) := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [readPlan,offsetY]
    change Grid.left (N M z) + 37 < MixedGrid.width (N M z)
    unfold Grid.left MixedGrid.width MixedGrid.count; omega
  · simp only [readPlan,offsetY]
    exact fun _ hi hj => ReturnPath.at_block hi hj
  · simp only [readPlan]
    exact special_read M z
  simp only [readPlan,dirs,List.length_replicate]
  intro j hj i hi
  rw [extra_read M z _ hj]
  have hk : (reads M z).length - (j+1) < (reads M z).length := by omega
  have hu := ReturnPath.on_slot (N := N M z) (r := physicalRows M z) (y := Y M z) hk hi
  rw [show (Grid.occ (N M z) (physicalRows M z) (Y M z)).length -
    ((reads M z).length - (j+1)+1) = j by change (reads M z).length - _ = j; omega] at hu
  exact hu

theorem guard_clear : ReturnPath.Clear (N M z) (physicalRows M z) (Y M z) (selector M z) := by
  have hu : y M z ∈ vars (program M z) := by
    rw [program_vars,← totalR]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  apply ReturnPath.clear_of_guard (F := array M z) (allocation M z) hu
  intro j hj
  have hp : program M z = [first M z] ++ pivot M z :: rest M z := rfl
  have ht := (pivot_legal M z).2.2 (show bit (pivot M z) ≠ 0 from Nat.succ_ne_zero _)
  exact ht.2 _ (guard_slot hp (List.mem_of_mem_tail hj))

theorem marked : (readPlan M z).Marked (table M z) (addr M z) (run M z) := by
  have he : run M z = [opening M z] ++ selector M z :: suffix M z := run_eq M z
  refine ReturnPath.verified (readPlan M z) (layoutPlan M z) he rfl
    (regular M z (fun _ => false)).line ?_ ?_ (assigned M z)
    ?_ ?_ ?_ ?_ ?_
  · simp only [readPlan]; exact Y_at M z
  · simp only [selector,MixedGrid.replace,main]
  · simp only [physicalInputs,readPlan]
  · simp only [readPlan,offsetY]
  · simp only [readPlan,dirs,reads]
  · rw [show (readPlan M z).y = Y M z by simp only [readPlan]]
    exact route_ok M z
  · simp only [readPlan]; exact guard_clear M z

def scheduled (C : Trace M) : Scheduled z where
  n := MixedGrid.width (N M z)
  initialPairs := MixedGrid.initial (N M z)
  domain := MixedGrid.domain (N M z)
  routes := table M z
  addresses := addr M z
  events := run M z
  schedule := layoutPlan M z
  memory := memory M z
  bank b := data M z (logical M z b)
  check := checkEvent M z
  slot := publicSlot M z
  only := only_public M z
  trace := C.code z
  selector := readPlan M z
  room := C.room (children_length M z)
  regular := by simp only [readPlan]; exact regular M z
  boundaries := boundaries M z C
  marked := marked M z

theorem semantic : ∃ F : ∀ z, Scheduled z, (Scheduled.compiler F).Correct := by
  obtain ⟨U⟩ := uniform
  obtain ⟨C⟩ := trace_uniform U
  exact ⟨fun t => scheduled U t C,Scheduled.correct _⟩

end SmithOdd.Undirected.Book
