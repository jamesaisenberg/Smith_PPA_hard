module
public import SmithOdd.MixedPlan
public import SmithOdd.HubBinding

/-! Five extra read slots and four fixed pairs in the last interval. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open Grid (Rows Slots entries indices pinsOf cells)

def more (p : ℕ) (I : Inputs) : Slots :=
  [(p+1,I.t),(p+7,I.x),(p+15,I.a),(p+21,I.y),(p+29,I.a)]
def pads (p : ℕ) : Wiring := [(p+38,p+37),(p+13,p+14),(p+27,p+28),(p+35,p+36)]
def slots (N : ℕ) (r : Rows) (I : Inputs) := Grid.slots N r ++ more (Grid.left N) I
def occ (N : ℕ) (r : Rows) (I : Inputs) := indices (slots N r I)
def spacers (N : ℕ) : Wiring := [(1,2),(width N-1,0)]
def padding (N : ℕ) := Grid.padding N ++ pads (Grid.left N)
def fixed (N : ℕ) (r : Rows) (I : Inputs) :=
  spacers N ++ padding N ++ Hub.Memory.readList (occ N r I 0) false

def Listed (I : Inputs) (C : Keys) :=
  I.a ∈ C ∧ I.t ∈ C ∧ I.x ∈ C ∧ I.y ∈ C

variable {I : Inputs} {N x y : ℕ} {r : Rows} {C : Keys}

theorem occ_eq (N : ℕ) (r : Rows) (I : Inputs) (y : ℕ) :
    occ N r I y = Grid.occ N r y ++ indices (more (Grid.left N) I) y := by
  simp only [occ,Grid.occ,slots,indices,List.filter_append,List.map_append]

theorem more_span (p : ℕ) (I : Inputs) :
    (ends (pads p) ++ pinsOf (more p I)).Perm (List.range' (p+1) 38) := by
  have h : (ends (pads 0) ++ pinsOf (more 0 ⟨0,0,0,0⟩)).Perm (List.range' 1 38) := by
    decide +kernel
  exact h.map (fun i => p+i)

theorem all_span (r : Rows) (N : ℕ) (I : Inputs) :
    (ends (padding N) ++ pinsOf (slots N r I)).Perm (List.range' 3 (24*N+38)) := by
  rw [padding,ends_append,slots,show pinsOf (Grid.slots N r ++ more (Grid.left N) I) =
    pinsOf (Grid.slots N r) ++ pinsOf (more (Grid.left N) I) from List.flatMap_append,
    ← List.range'_append_1,show 3+24*N = Grid.left N+1 by unfold Grid.left; omega]
  apply List.Perm.trans _ ((Grid.all_span r N).append (more_span _ I))
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem coverage (hs : Grid.Listed N r C) (hi : Listed I C) (hn : (0 :: C).Nodup) :
    (ends (fixed N r I) ++ C.flatMap (fun y => cells (occ N r I y))).Perm (List.range (width N)) := by
  have hp := Grid.by_id (L := slots N r I) hn (by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hs.member ht
    obtain ⟨ha,ht',hx,hy⟩ := hi
    simp only [more,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> simp [ha,ht',hx,hy])
  rw [List.flatMap_cons] at hp
  have hz := Grid.cells_signal (occ N r I 0) false
  have hx : (ends (Hub.Memory.readList (occ N r I 0) false) ++
      C.flatMap (fun y => cells (occ N r I y))).Perm (pinsOf (slots N r I)) :=
    (hz.append_right _).trans hp
  rw [fixed,ends_append,ends_append,List.append_assoc,List.append_assoc]
  apply (List.Perm.append_left _ ((List.Perm.append_left _ hx).trans (all_span r N I))).trans
  have he : ends (spacers N) = [1,2,width N-1,0] := rfl
  rw [he,List.range_eq_range',show width N = 3 + (24*N+38+1) by unfold width count; omega,
    ← List.range'_append_1 (m := 3),← List.range'_append_1 (m := 24*N+38)]
  simp only [Nat.zero_add,show 3+(24*N+38+1)-1 = 3+(24*N+38) by omega]
  change (1::2::(3+(24*N+38))::0::List.range' 3 (24*N+38)).Perm
    (0::1::2::(List.range' 3 (24*N+38) ++ [3+(24*N+38)]))
  apply (List.perm_middle (a := 0) (l₁ := [1,2,3+(24*N+38)])).trans
  exact .cons _ (.cons _ (.cons _ (List.perm_append_comm (l₁ := [3+(24*N+38)]))))

end SmithOdd.Undirected.MixedGrid
