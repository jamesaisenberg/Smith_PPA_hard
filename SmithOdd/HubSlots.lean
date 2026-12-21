module
public import SmithOdd.HubGrid

/-! Issue a list of read sites for each variable. A variable is named by
the marker to which its storage word attaches. Marker 0 is reserved for
the constant false signal. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

open Network

abbrev Slots := List (ℕ × ℕ)
def entries (r : Rows) (i : ℕ) : Slots :=
  [(left i+1,(r i).1),(left i+7,(r i).2.1),(left i+15,(r i).2.2)]

def slots (N : ℕ) (r : Rows) : Slots := (List.range N).flatMap (entries r)
def indices (L : Slots) (y : ℕ) := (L.filter fun t => t.2 == y).map Prod.fst
def occ (N : ℕ) (r : Rows) := indices (slots N r)

def assign (r : Rows) (key : ℕ → ℕ) : Rows :=
  fun i => (key (r i).1,key (r i).2.1,key (r i).2.2)

def spacers (N : ℕ) : Wiring := [(1,2),(width N-1,0)]
def padding (N : ℕ) : Wiring := (List.range N).flatMap (fun i => pad (left i))
def fixed (N : ℕ) (r : Rows) :=
  spacers N ++ padding N ++ Hub.Memory.readList (occ N r 0) false

def cells (L : List ℕ) := L.flatMap fun x => List.range' x 6
def pinsOf (L : Slots) := L.flatMap fun t => List.range' t.1 6

variable {N i j x y : ℕ} {r : Rows} {L : Slots} {C : Keys} {T : Table}

theorem indices_mem : x ∈ indices L y ↔ (x,y) ∈ L := by
  simp [indices]

theorem occ_mem : x ∈ occ N r y ↔
    ∃ i < N, (x = left i+1 ∧ y = (r i).1) ∨ (x = left i+7 ∧ y = (r i).2.1) ∨
      (x = left i+15 ∧ y = (r i).2.2) := by
  simp [occ,indices_mem,slots,entries]

def Listed (N : ℕ) (r : Rows) (C : Keys) :=
  ∀ i < N, (r i).1 ∈ 0 :: C ∧ (r i).2.1 ∈ 0 :: C ∧ (r i).2.2 ∈ 0 :: C

theorem Listed.member (h : Listed N r C) (hx : (x,y) ∈ slots N r) : y ∈ 0 :: C := by
  obtain ⟨i,hi,hm⟩ := occ_mem.mp (indices_mem.mpr hx)
  have hh := h i hi
  rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> tauto

theorem cells_signal (L : Keys) (b : Bool) :
    (ends (Hub.Memory.readList L b)).Perm (cells L) := by
  induction L with
  | nil => exact .refl _
  | cons i L ih =>
    change (ends (signal i b ++ _)).Perm (List.range' i 6 ++ _)
    rw [ends_append]
    exact (signal_ends i b).append ih

private theorem single (t : ℕ × ℕ) (h : C.Nodup) (hm : t.2 ∈ C) :
    C.flatMap (fun j => cells (indices [t] j)) = List.range' t.1 6 := by
  obtain ⟨P,R,he⟩ := List.mem_iff_append.mp hm
  rw [he] at h ⊢
  have hn := List.nodup_append.mp h
  have hl : t.2 ∉ P := fun ht => hn.2.2 _ ht _ List.mem_cons_self rfl
  have hr := (List.nodup_cons.mp hn.2.1).1
  have aux (L : Keys) (hn : t.2 ∉ L) :
      L.flatMap (fun j => cells (indices [t] j)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    have hne : t.2 ≠ j := fun he => hn (he.symm ▸ hj)
    simp [cells,indices,hne]
  rw [List.flatMap_append,List.flatMap_cons,aux _ hl,aux _ hr]
  simp [indices,cells]

theorem by_id (h : C.Nodup) (hm : ∀ t ∈ L, t.2 ∈ C) :
    (C.flatMap (fun j => cells (indices L j))).Perm (pinsOf L) := by
  induction L with
  | nil => simp [cells,indices,pinsOf]
  | cons t L ih =>
    have hi := ih (fun u hu => hm u (List.mem_cons_of_mem _ hu))
    have hh (j : ℕ) : cells (indices (t :: L) j) =
        cells (indices [t] j) ++ cells (indices L j) := by
      rw [show t :: L = [t] ++ L from rfl,indices,List.filter_append,List.map_append,cells,
        List.flatMap_append]
      rfl
    simp_rw [hh]
    apply (List.flatMap_append_perm _ _ _).symm.trans
    rw [single t h (hm t List.mem_cons_self)]
    exact List.Perm.append_left _ hi

theorem tile_span (r : Rows) (i : ℕ) :
    (ends (pad (left i)) ++ pinsOf (entries r i)).Perm (List.range' (left i+1) 24) := by
  have hp := ports_ends (left i) false false false
  rw [ports,ends_append,ends_append,ends_append] at hp
  exact List.perm_append_comm.trans hp

theorem all_span (r : Rows) (N : ℕ) :
    (ends (padding N) ++ pinsOf (slots N r)).Perm (List.range' 3 (24*N)) := by
  induction N with
  | zero => exact .refl _
  | succ N ih =>
    rw [show padding (N+1) = padding N ++ pad (left N) by
      simp [padding,List.range_succ],ends_append,show slots (N+1) r = slots N r ++ entries r N by
      simp [slots,List.range_succ],show pinsOf (slots N r ++ entries r N) =
        pinsOf (slots N r) ++ pinsOf (entries r N) from List.flatMap_append,
      Nat.mul_succ,← List.range'_append_1,show 3+24*N = left N+1 by unfold left; omega]
    simp only [List.append_assoc]
    apply List.Perm.trans _ (ih.append (tile_span r N))
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem coverage (hs : Listed N r C) (hn : (0 :: C).Nodup) :
    (ends (fixed N r) ++ C.flatMap (fun y => cells (occ N r y))).Perm (List.range (width N)) := by
  have hp := by_id (L := slots N r) hn (fun t ht => hs.member ht)
  rw [List.flatMap_cons] at hp
  have hz := cells_signal (occ N r 0) false
  have hx : (ends (Hub.Memory.readList (occ N r 0) false) ++
      C.flatMap (fun y => cells (occ N r y))).Perm (pinsOf (slots N r)) :=
    (hz.append_right _).trans hp
  rw [fixed,ends_append,ends_append,List.append_assoc,List.append_assoc]
  apply (List.Perm.append_left _ ((List.Perm.append_left _ hx).trans (all_span r N))).trans
  have he : ends (spacers N) = [1,2,width N-1,0] := rfl
  rw [he,width,List.range_eq_range',show 4+24*N = 3 + (24*N+1) by omega,
    ← List.range'_append_1,← List.range'_append_1 (m := 24*N)]
  simp only [Nat.zero_add,show 3+(24*N+1)-1 = 3+24*N by omega]
  change (1::2::(3+24*N)::0::List.range' 3 (24*N)).Perm
    (0::1::2::(List.range' 3 (24*N) ++ [3+24*N]))
  apply (List.perm_middle (a := 0) (l₁ := [1,2,3+24*N])).trans
  exact .cons _ (.cons _ (.cons _ (List.perm_append_comm (l₁ := [3+24*N]))))

end SmithOdd.Pairing.Schedule.Grid
