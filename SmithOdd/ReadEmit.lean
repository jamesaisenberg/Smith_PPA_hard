module
public import SmithOdd.ReadOutside

/-! A direct generator for the complete wire list. Slot 3 of the next
cell receives the previous dummy wire. The final cell uses pin 1. -/
@[expose] public section
namespace SmithOdd.Hub.ReadChain
open Network Pairing Tape
variable (pin pos : ℕ → ℕ) (n : ℕ)

def join (j : ℕ) := if j < n then pos (58+24*j+3) else pin 1

def baseName (i : ℕ) :=
  if i < 14 then (if i = 1 then join pin pos n 0 else pin i) else pos (i-14)

def cellName (j i : ℕ) :=
  if i < 24 then pos (58+24*j+i) else if i < 30 then pin (14+6*j+(i-24))
  else if i = 30 then join pin pos n (j+1) else pos 0

def emit (dirs : List Bool) :=
  rename (baseName pin pos n) ChordRing.base.legs ++
    (List.range dirs.length).flatMap (fun j =>
      rename (cellName pin pos n j) (ReadCell.wires (dirs.getD j false)))

theorem emit_snoc (L : List Bool) (d : Bool) :
    emit pin pos n (L ++ [d]) = emit pin pos n L ++
      rename (cellName pin pos n L.length) (ReadCell.wires d) := by
  rw [emit,emit,List.length_append,List.length_singleton,List.range_succ,
    List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
  have he : (L ++ [d]).getD L.length false = d := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp
  rw [he]
  congr 2
  apply List.flatMap_congr
  intro j hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (List.mem_range.mp hj),
    List.getD_eq_getElem?_getD]

private theorem grow_legs (C : ChordRing) (d : Bool) (h : 1 < C.r) (f : ℕ → ℕ) :
    rename f (C.grow d h).legs = rename (f ∘ C.embed) C.legs ++
      rename (f ∘ C.cell) (ReadCell.wires d) := by
  simp only [ChordRing.legs,ChordRing.chord,ChordRing.grow,ChordRing.appendBody,rename,
    List.map_cons,List.map_append,List.map_map,Function.comp_def,ChordRing.embed_pos]
  rfl

theorem emit_eq (dirs : List Bool) (f : ℕ → ℕ) (hn : dirs.length ≤ n)
    (ha : ∀ i < (build dirs).ring.r, f i = if i = 1 then join pin pos n dirs.length else pin i)
    (hb : ∀ i, f ((build dirs).ring.r+i) = pos i) :
    rename f (build dirs).ring.legs = emit pin pos n dirs := by
  induction dirs using List.reverseRecOn generalizing f with
  | nil =>
    have he : f = baseName pin pos n := by
      funext i
      unfold baseName
      split
      next hi => exact ha _ hi
      next hi =>
        have h : (build []).ring.r = 14 := rfl
        have ht := hb (i-14)
        rw [h,Nat.add_sub_of_le (by omega)] at ht
        exact ht
    rw [he,emit,List.length_nil,List.range_zero,List.flatMap_nil,List.append_nil]
    rfl
  | append_singleton L d ih =>
    let C := (build L).ring
    have hr : C.r = 14+6*L.length := (layout L).1
    have hl : C.n = 58+24*L.length := (layout L).2.1
    rw [List.length_append,List.length_singleton] at hn ha
    rw [snoc] at ha hb ⊢
    change ∀ i < C.r+6, f i = if i = 1 then join pin pos n (L.length+1) else pin i at ha
    change ∀ i, f (C.pos i) = pos i at hb
    have he : f ∘ C.cell = cellName pin pos n L.length := by
      funext i
      unfold Function.comp ChordRing.cell cellName
      split
      · rw [hb,hl]
      split
      · rw [ha _ (by omega),ite_eq_right (by omega),hr]
      split
      · rw [ha 1 (by omega),ite_eq_left rfl]
      · exact hb 0
    change rename f (C.grow d (build L).wide).legs = _
    rw [emit_snoc,grow_legs,he]
    refine congrArg (· ++ _) (ih _ (by omega) ?_ ?_)
    · intro i hi
      change i < C.r at hi
      rw [Function.comp_apply,C.embed_pin hi]
      split
      · rw [ChordRing.cell_pos _ (by decide : 3 < 24),hb,hl,join,ite_eq_left (by omega)]
      next h => rw [ha _ (by omega),ite_eq_right h]
    · intro i
      rw [Function.comp_apply,ChordRing.embed_pos]
      exact hb _

theorem legs {D : Scheme} {dirs : List Bool} (A : Site D (build dirs).ring) :
    rename A.label (build dirs).ring.legs =
      emit A.pin (A.shape.board.pos A.y) dirs.length dirs := by
  apply emit_eq _ _ _ _ _ le_rfl _ A.loc
  intro i hi
  rw [A.socket hi,join,ite_eq_right (Nat.lt_irrefl _)]
  split <;> simp_all

end SmithOdd.Hub.ReadChain
