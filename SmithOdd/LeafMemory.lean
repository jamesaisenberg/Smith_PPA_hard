module

public import SmithOdd.LeafMarkers
public import SmithOdd.MixedSlots

@[expose] public section

/-! The actual generated memory, with its root program, read lists
and per-occurrence directions. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def physicalRows := Grid.assign (rows (array M z)) (wire M z)
def physicalInputs : MixedGrid.Inputs :=
  ⟨wire M z (A M z),wire M z (T M z),wire M z (x M z),Y M z⟩

theorem listed : Grid.Listed (N M z) (rows (array M z)) (targets (program M z)) := by
  intro i hi
  change Scope (fun x => x ∈ 0 :: targets (program M z)) (blocks (program M z) i)
  have hm : blocks (program M z) i ∈ layout (program M z) := by
    change i < (layout (program M z)).length at hi
    simp only [blocks,atSlot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some,List.getElem_mem]
  rcases List.mem_append.mp hm with hh|hh
  · obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hh
    exact chunk_scope (program_legal M z _ ht) hc
  rw [List.mem_singleton.mp hh]
  exact ⟨List.mem_cons_self,List.mem_cons_self,List.mem_cons_self⟩

theorem physical_listed : Grid.Listed (N M z) (physicalRows M z) (children M z) := by
  intro i hi
  have hp := (perm_children M z).cons 0
  obtain ⟨h1,h2,h3⟩ := (listed M z).assign (labels M z) i hi
  exact ⟨hp.mem_iff.mpr h1,hp.mem_iff.mpr h2,hp.mem_iff.mpr h3⟩

theorem wire_child (i : ℕ) (hi : i ≠ 0) (hd : domain M z i) : wire M z i ∈ children M z := by
  apply List.mem_map.mpr
  refine ⟨i,(coords_perm M z).mem_iff.mpr ?_,rfl⟩
  exact Grid.hidden_mem.mpr ⟨(List.mem_cons.mp ((target_mem M z i).mpr hd)).resolve_left hi,hi⟩

theorem input_listed : MixedGrid.Listed (physicalInputs M z) (children M z) := by
  simp only [MixedGrid.Listed,physicalInputs,Y]
  have hc := wire_child M z
  have hh (i : ℕ) (hi : i ≤ 3) : stop M z + i ≤ spanL M z + spanR M z :=
    le_trans (Nat.add_le_add_left hi (stop M z)) (Nat.le_add_right (spanL M z) _)
  have hr (i : ℕ) (hi : i ≤ 2) : spanL M z + i ≤ spanL M z + spanR M z :=
    Nat.add_le_add_left (le_trans hi (right_big M z)) _
  exact ⟨hc (A M z) (Nat.succ_ne_zero _) (hh 1 (by decide)),
    hc (T M z) (Nat.succ_ne_zero _) (hh 2 (by decide)),
    hc (x M z) (Nat.succ_ne_zero _) (hr 1 (by decide)),
    hc (y M z) (Nat.succ_ne_zero _) (hr 2 le_rfl)⟩

theorem child_present (i : ℕ) (hi : i ∈ children M z) :
    0 < (MixedGrid.occ (N M z) (physicalRows M z) (physicalInputs M z) i).length := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((perm_children M z).mem_iff.mp hi)
  obtain ⟨j,hj,hh⟩ := (program_used M z u hu).in_layout
  obtain ⟨s,hs⟩ := Grid.touch_of_used hh
  have ho : s ∈ Grid.occ (N M z) (rows (array M z)) u := Grid.occ_mem.mpr ⟨j,hj,hs⟩
  rw [MixedGrid.occ_eq]
  exact List.length_pos_of_mem (List.mem_append_left _ (Grid.occ_assign ho (wire M z)))

theorem ids_nodup : (0 :: children M z).Nodup :=
  ((perm_children M z).cons 0).symm.nodup (allocation M z).nodup

def memory : Hub.Memory where
  root := (layoutPlan M z).root
  children := children M z
  fixed := MixedGrid.fixed (N M z) (physicalRows M z) (physicalInputs M z)
  occ := MixedGrid.occ (N M z) (physicalRows M z) (physicalInputs M z)
  mode := Grid.mode (labels M z) (run M z)
  distinct := children_nodup M z
  hidden := children_hidden M z
  present := child_present M z
  coverage := MixedGrid.coverage (physical_listed M z) (input_listed M z) (ids_nodup M z)

theorem only_public : UniqueExit (run M z) (addr M z) (table M z) (memory M z)
    (publicSlot M z) (checkEvent M z) := unique_exit M z rfl

theorem boundaries (C : Trace M) (b : Setting) : Payload.Boundaries z.val
    (memory M z).children (C.code z) b (judge (addr M z) (data M z (logical M z b)))
    (table M z) (checkEvent M z) := (alignment M z b).physical C

end SmithOdd.Undirected.Book
