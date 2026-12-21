module
public import SmithOdd.ReadCell

/-! Append one read at the end of the cycle. The old dummy's wire
now ends at the fourth new position. All old cycle indices stay fixed. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

def pos (i : ℕ) := C.r+6+i

def cell (i : ℕ) : ℕ :=
  if i < 24 then C.pos (C.n+i) else if i < 30 then C.r+(i-24)
  else if i = 30 then 1 else C.pos 0

def embed (i : ℕ) : ℕ :=
  if i < C.r then (if i = 1 then C.cell 3 else i) else i+6

@[simp] theorem embed_pos (i : ℕ) : C.embed (C.r+i) = C.pos i := by
  unfold embed pos; split <;> omega

theorem embed_pin {i : ℕ} (hi : i < C.r) :
    C.embed i = if i = 1 then C.cell 3 else i := ite_eq_left hi

theorem cell_pos {i : ℕ} (hi : i < 24) : C.cell i = C.pos (C.n+i) := ite_eq_left hi

theorem cell_pin {i : ℕ} (hi : i < 6) : C.cell (24+i) = C.r+i := by
  simp [cell,show 24+i < 30 by omega]

@[simp] theorem cell_d : C.cell 30 = 1 := rfl
@[simp] theorem cell_p : C.cell 31 = C.pos 0 := rfl

def appendBody (rev : Bool) :=
  Tape.rename C.embed C.body ++ Tape.rename C.cell (ReadCell.wires rev)

private theorem more {n : ℕ} (h : 0 < n) (m : ℕ) :
    positive (n+m) = positive n ++ (List.range m).map (n+·) := by
  rw [positive,List.range_add,pos_range h,List.cons_append,List.tail_cons]

private theorem cells : (List.range 31).map C.cell =
    (List.range 24).map (fun i => C.pos (C.n+i)) ++
      (List.range 6).map (C.r+·) ++ [1] := by
  rw [show 31 = 24+6+1 by rfl,List.range_add,List.range_add,List.map_append,
    List.map_append,List.map_map]
  have h1 : (List.range 24).map C.cell = (List.range 24).map (fun i => C.pos (C.n+i)) :=
    List.map_congr_left fun _ hi => C.cell_pos (List.mem_range.mp hi)
  have h2 : (List.range 6).map (C.cell ∘ (24+·)) = (List.range 6).map (C.r+·) :=
    List.map_congr_left fun _ hi => C.cell_pin (List.mem_range.mp hi)
  rw [h1,h2]; rfl

theorem append_cover (rev : Bool) (wide : 1 < C.r) :
    (ends ((C.pos C.l,C.pos (C.l+6)) :: C.appendBody rev)).Perm
      (positive (C.r+6) ++ (positive (C.n+24)).map C.pos) := by
  have h0 := C.parity.inside
  have e : positive C.r = 1 :: (positive C.r).tail := by
    rw [show C.r = (C.r-2)+1+1 by omega]
    simp [positive,List.range_eq_range',List.range'_succ]
  have h1 : (positive C.r).map C.embed = [C.cell 3] ++ (positive C.r).tail := by
    rw [e,List.map_cons,C.embed_pin wide,ite_eq_left rfl,List.tail_cons]
    congr 1
    conv => rhs; rw [← List.map_id (positive C.r).tail]
    apply List.map_congr_left
    intro i hi
    have hn : i ≠ 1 := by
      have hnd : (positive C.r).Nodup := List.nodup_range.tail
      rw [e,List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hi)
    rw [C.embed_pin (positive_mem.mp (List.mem_of_mem_tail hi)).2,ite_eq_right hn]; rfl
  have ho : (ends ((C.pos C.l,C.pos (C.l+6)) :: Tape.rename C.embed C.body)).Perm
      (([C.cell 3] ++ (positive C.r).tail) ++ (positive C.n).map C.pos) := by
    have h := C.cover.map C.embed
    rw [List.map_append,h1,List.map_map] at h
    have he : C.embed ∘ (C.r+·) = C.pos := funext C.embed_pos
    rw [he,← Tape.rename_ends] at h
    simpa only [Tape.rename,List.map_cons,embed_pos] using h
  have hc := (ReadCell.cover rev).map C.cell
  rw [List.map_cons,C.cells,← Tape.rename_ends] at hc
  change (ends (((C.pos C.l,C.pos (C.l+6)) :: Tape.rename C.embed C.body) ++
    Tape.rename C.cell (ReadCell.wires rev))).Perm _
  rw [ends_append,more C.many,more (show 0 < C.n by omega),List.map_append,List.map_map]
  have hp : positive C.r = [1] ++ (positive C.r).tail := e
  rw [← Multiset.coe_eq_coe,← Multiset.coe_add,Multiset.coe_eq_coe.mpr ho]
  conv => rhs; rw [hp]
  have ht : ([C.cell 3] ++ ends (Tape.rename C.cell (ReadCell.wires rev))).Perm _ := hc
  have hu := Multiset.coe_eq_coe.mpr ht
  simp only [← Multiset.coe_add] at hu ⊢
  calc
    _ = (([C.cell 3] : List ℕ) : Multiset ℕ) + (ends (Tape.rename C.cell (ReadCell.wires rev)) : Multiset ℕ) +
      (((positive C.r).tail : Multiset ℕ) + ((positive C.n).map C.pos : Multiset ℕ)) := by ac_rfl
    _ = _ := by rw [hu]; simp only [Function.comp_def]; ac_rfl

def grow (rev : Bool) (wide : 1 < C.r) : ChordRing where
  r := C.r+6
  many := by omega
  n := C.n+24
  l := C.l
  parity := ⟨by have := C.parity.even; omega,C.parity.left,C.parity.right,
    C.parity.ordered,by have := C.parity.inside; omega⟩
  body := C.appendBody rev
  cover := C.append_cover rev wide

end SmithOdd.Hub.ChordRing
