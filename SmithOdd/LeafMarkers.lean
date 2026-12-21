module

public import SmithOdd.LeafPlan

@[expose] public section

/-! Marker allocation and the unique public exit. The permutation used
for decoding puts the selector child last. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def labels := marks (addr M z) (table M z) (run M z)
def wire := Grid.key (labels M z) (targets (program M z))
def children := (coords M z).map (wire M z)
def earlier := ((window 0 (spanL M z) ++ [x M z]) ++ names (copyR M z)).map (wire M z)
def Y := wire M z (y M z)
def publicSlot := (labels M z).getD 2 0
def logical := Grid.logical (labels M z) (targets (program M z))

theorem run_length : (run M z).length = (program M z).length := by
  rw [← events_length,run_eq,original_events]; rfl

theorem allocation : Grid.Targets (labels M z) (targets (program M z)) :=
  Grid.targets _ _ (by rw [targets,List.length_map,run_length]) (unique M z)

theorem perm_children : (children M z).Perm (Grid.children (labels M z) (targets (program M z))) :=
  (coords_perm M z).map (wire M z)

theorem children_nodup : (children M z).Nodup :=
  (perm_children M z).symm.nodup (List.nodup_cons.mp (allocation M z).nodup).2

theorem children_hidden (i : ℕ) (hi : i ∈ children M z) :
    ∃ k < (layoutPlan M z).root.cmds.length, i = 2*k+3 :=
  (layoutPlan M z).hidden ((allocation M z).child ((perm_children M z).mem_iff.mp hi))

theorem children_length : (children M z).length = (coords M z).length := List.length_map _

theorem children_last : children M z = earlier M z ++ [Y M z] := by
  rw [children,coords,List.map_append]; rfl

theorem alignment (b : Setting) : Aligned M z (children M z) b (logical M z b) := by
  refine ⟨Grid.logical_zero _ _ _,?_⟩
  rw [children,List.map_map]
  exact List.map_congr_left fun _ hi =>
    ((allocation M z).on_bit b ((coords_perm M z).mem_iff.mp hi)).symm

theorem wire_at {P R : List Schedule.Event} {q : Schedule.Event}
    (he : run M z = P ++ q :: R)
    (h : (targets (program M z)).getD P.length 0 ≠ 0) :
    wire M z ((targets (program M z)).getD P.length 0) =
      marker (addr M z) (beforeJobs (table M z) P q) := by
  have hi : P.length < (labels M z).length := by simp [labels,Grid.marks_length,he]
  rw [wire,(allocation M z).key_at hi h,← Grid.mark_at (addr M z) (table M z) he]
  simp [labels,List.getD_eq_getElem?_getD,show P.length < (marks (addr M z) (table M z)
    (run M z)).length from hi]

theorem Y_at : Y M z =
    marker (addr M z) (beforeJobs (table M z) [opening M z] (selector M z)) := by
  have h : run M z = [opening M z] ++ selector M z :: suffix M z := run_eq M z
  have he : (targets (program M z)).getD [opening M z].length 0 = y M z := by
    rw [targets_program]; rfl
  unfold Y
  rw [← he]
  exact wire_at M z h (by rw [he,y]; omega)

theorem slot_at : publicSlot M z = marker (addr M z)
    (beforeJobs (table M z) [opening M z,selector M z] (checkEvent M z)) := by
  obtain ⟨R,hR⟩ := check_at M z
  exact Grid.mark_at _ _ hR

theorem only_zero (i : ℕ) (hi : i < (targets (program M z)).length)
    (hz : (targets (program M z)).getD i 0 = 0) : i = 2 := by
  rw [targets_program] at hi hz
  have hn : 0 ∉ names (copyR M z) ++ (window 0 (spanL M z)).reverse := by
    simp [copyR_names,window_mem]
  match i with
  | 0 => change x M z = 0 at hz; unfold x at hz; omega
  | 1 => change y M z = 0 at hz; unfold y at hz; omega
  | 2 => rfl
  | i+3 =>
    simp only [List.length_cons] at hi
    have ht : i < (names (copyR M z) ++ (window 0 (spanL M z)).reverse).length := by omega
    change (names (copyR M z) ++ (window 0 (spanL M z)).reverse).getD i 0 = 0 at hz
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some] at hz
    have hm := List.getElem_mem ht
    rw [hz] at hm
    exact (hn hm).elim

theorem unique_exit {H : Hub.Memory} (h : H.children = children M z) :
    UniqueExit (run M z) (addr M z) (table M z) H (publicSlot M z) (checkEvent M z) := by
  obtain ⟨R,he⟩ := check_at M z
  refine ⟨⟨_,_,he,slot_at M z⟩,?_,?_⟩
  · rw [h,slot_at,(perm_children M z).mem_iff,labels,Grid.is_child (allocation M z) he,targets_program]
    exact not_not.mpr rfl
  intro i hi hn
  obtain ⟨P,q,R,hq,rfl⟩ := marks_mem.mp hi
  rw [h,(perm_children M z).mem_iff,labels,Grid.is_child (allocation M z) hq,not_not] at hn
  have hp := only_zero M z P.length (by rw [targets,List.length_map,← run_length,hq]; simp) hn
  rw [← Grid.mark_at _ _ hq,hp]; rfl

end SmithOdd.Undirected.Book
