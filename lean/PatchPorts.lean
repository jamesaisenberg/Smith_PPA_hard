import DataTable

/-! Account for the end of every fixed bridge, including all three
junctions in the idle X signal when the Y writer opens. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape

abbrev Bag := Multiset ℕ
def bag (A : List ℕ) : Bag := A

theorem bag_eq {A B : List ℕ} : bag A = bag B ↔ A.Perm B := Multiset.coe_eq_coe
theorem bag_app (A B : List ℕ) : bag (A++B) = bag A + bag B := (Multiset.coe_add ..).symm
theorem bag_cons (x : ℕ) (A : List ℕ) : bag (x::A) = {x} + bag A :=
  (Multiset.singleton_add x (bag A)).symm
theorem bag_nil : bag [] = 0 := rfl
theorem bag_flat {α : Type} (L : List α) (f : α → List ℕ) :
    bag (L.flatMap f) = (L.map (fun x => bag (f x))).sum := by
  induction L with
  | nil => rfl
  | cons => simp_all only [List.flatMap_cons,bag_app,List.map_cons,List.sum_cons]

theorem bag_map {α : Type} (L : List α) (f : α → ℕ) :
    bag (L.map f) = (L.map (fun x => ({f x} : Bag))).sum := by
  induction L with
  | nil => rfl
  | cons => simp_all only [List.map_cons,bag_cons,List.sum_cons]

theorem zip_ends (A B : List ℕ) (h : A.length = B.length) :
    bag (ends (A.zip B)) = bag A + bag B := by
  induction A generalizing B with
  | nil => cases B <;> simp_all [bag_nil,ends]
  | cons x A ih =>
    cases B with
    | nil => simp at h
    | cons y B =>
      change bag (x::y::ends (A.zip B)) = _
      rw [bag_cons,bag_cons,ih B (by simpa using h),bag_cons,bag_cons]
      ac_rfl

theorem cable_bag (x : ℕ) (B : List Read) :
    (cables x B).Perm (cells B) :=
  List.Perm.flatMap_left _ (fun _ _ => six_perm ..)

def picks := [30,32,34]
def taps := [8,10,12]

theorem more_ends (Y I x : ℕ) (B : List Read) :
    bag (ends (more Y I x B)) =
      bag ((List.range' 14 (6*B.length)).map (terminal I)) + bag ((cells B).map (dataPin Y)) := by
  rw [more,zip_ends _ _ (by simp [len_cables]),bag_eq.mpr ((cable_bag x B).map (dataPin Y))]

private theorem tie_count (Y I x : ℕ) (s v : Bool) :
    bag (ends (tie Y I x s v)) + (if s then bag (taps.map (terminal I)) else 0) =
      bag ((List.range' 2 12).map (terminal I)) +
      bag ((List.range' (x+19) 6).map (dataPin Y)) + (if s then bag (picks.map contact) else 0) := by
  rw [tie,ends_append,bag_app,zip_ends _ _ (by cases s <;> rfl)]
  have he := bag_eq.mpr ((six_perm (x+19) false true).map (dataPin Y))
  rw [he]
  have hh : bag (ends (ctl I s v)) + bag (focus I s) +
      (if s then bag (taps.map (terminal I)) else 0) =
      bag ((List.range' 2 12).map (terminal I)) + (if s then bag (picks.map contact) else 0) := by
    cases s
    · have hn := bag_eq.mpr ((Schedule.Grid.signal_ends 7 v).map (terminal I))
      simp only [ctl,Bool.false_eq_true,ite_false,_root_.SmithOdd.Tape.rename_ends,hn,add_zero]
      simp only [focus,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        Bool.false_eq_true,ite_false,bag_cons,bag_nil,add_zero]
      norm_num only
      ac_rfl
    · simp only [ctl,plugs,focus,taps,picks,ends,List.flatMap_cons,List.flatMap_nil,List.cons_append,
        List.nil_append,ite_true,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        bag_cons,bag_nil,add_zero]
      norm_num only
      ac_rfl
  conv_lhs => rw [←add_assoc,add_right_comm,hh]
  ac_rfl

variable (M : Networks) (z : Known)

theorem harness_ends {i : ℕ} (hi : i ∈ ids M z) :
    bag (ends (harness M z i)) +
      (if i = y M z then bag (taps.map (terminal (borrow M z))) else 0) =
      bag ((cells (channel M z i)).map (dataSide M z)) +
      ({(board M z).pos 0 (mark M z i)} : Bag) + bag (pinsAt M z (mark M z i)) +
      (if i = y M z then bag (picks.map contact) else 0) := by
  have he := bag_eq.mpr (((ordered M z hi).flatMap_right group).map (dataSide M z))
  rw [List.flatMap_cons,List.map_append,bag_app] at he
  have hc := tie_count (borrow M z) (mark M z i) (offset M z i) (decide (i = y M z)) (fixedBit M z i)
  simp only [decide_eq_true_eq] at hc
  have ht : (if i = y M z then bag (taps.map (terminal (borrow M z))) else 0) =
      (if i = y M z then bag (taps.map (terminal (mark M z i))) else 0) := by
    split <;> simp_all only [borrow]
  change bag ((board M z).pos 0 (mark M z i) :: terminal (mark M z i) 1 ::
    ends (ties M z i ++ extensions M z i)) + _ =
    bag (((channel M z i).flatMap group).map (dataSide M z)) + _ + _ + _
  rw [bag_cons,bag_cons,ends_append,bag_app,extensions,more_ends,ht,←he,pinsAt,
    pins_from M z hi,List.map_append,bag_app,List.range'_succ,List.map_cons,bag_cons]
  unfold ties
  simp only [show 1+1=(2:ℕ) by rfl,group,headRead,cells,dataSide]
  have rearr (a b c d e : Bag) : a+(b+(c+d))+e = a+(b+((c+e)+d)) := by ac_rfl
  rw [rearr,hc]
  ac_rfl

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.harness_ends
