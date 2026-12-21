import PatchPorts
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape

theorem single_sum {L : List ℕ} {j : ℕ} (hn : L.Nodup) (hj : j ∈ L) (x : Bag) :
    (L.map fun i => if i = j then x else 0).sum = x := by
  have nil (S : List ℕ) (h : j ∉ S) : (S.map fun i => if i = j then x else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact ite_eq_right (fun he : i = j => h (he ▸ hi))
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hj
  obtain ⟨_,hb,ha⟩ := List.nodup_append.mp hn
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    nil A (fun h => ha _ h _ List.mem_cons_self rfl),nil B (List.nodup_cons.mp hb).1]
  simp

theorem replace_three (N Y : ℕ) (h : 34 < N) :
    bag ((List.range N).map (dataPin Y)) + bag (picks.map contact) =
      bag ((List.range N).map contact) + bag (taps.map (terminal Y)) := by
  have at_one (k : ℕ) :
      ({dataPin Y k} : Bag) +
        ((if k = 30 then ({contact 30} : Bag) else 0) +
         (if k = 32 then ({contact 32} : Bag) else 0) +
         (if k = 34 then ({contact 34} : Bag) else 0)) =
      ({contact k} : Bag) +
        ((if k = 30 then ({terminal Y 8} : Bag) else 0) +
         (if k = 32 then ({terminal Y 10} : Bag) else 0) +
         (if k = 34 then ({terminal Y 12} : Bag) else 0)) := by
    unfold dataPin
    split_ifs <;> simp_all [add_comm]
  have hs := congrArg List.sum (List.map_congr_left (l := List.range N) (fun k _ => at_one k))
  have h1 : 30 ∈ List.range N := List.mem_range.mpr (by omega)
  have h2 : 32 ∈ List.range N := List.mem_range.mpr (by omega)
  have h3 : 34 ∈ List.range N := List.mem_range.mpr h
  simp only [List.sum_map_add,single_sum List.nodup_range h1,single_sum List.nodup_range h2,
    single_sum List.nodup_range h3] at hs
  rw [bag_map,bag_map,bag_map,bag_map]
  simpa only [picks,taps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using hs

variable (M : Networks) (z : Known)
theorem span_big : 34 < Slots.span M z := by
  simp only [Slots.span,Slots.table,List.length_append,List.length_cons,List.length_nil]
  omega

theorem harness_all :
    bag (ends ((ids M z).flatMap (harness M z))) + bag (taps.map (terminal (borrow M z))) =
    bag (((ids M z).flatMap (fun i => cells (channel M z i))).map (dataSide M z)) +
    bag ((markers M z).map ((board M z).pos 0)) + bag (bankPins M z) + bag (picks.map contact) := by
  have ht := congrArg List.sum (List.map_congr_left (l := ids M z) (fun _ hi => harness_ends M z hi))
  have hn : (ids M z).Nodup := List.nodup_range'
  simp only [List.sum_map_add,single_sum hn (y_id M z)] at ht
  rw [ends_flat,bag_flat,List.map_flatMap,bag_flat,bankPins,bag_flat,bag_map (markers M z)]
  unfold markers ids at *
  simp only [List.map_map,Function.comp_def]
  exact ht

theorem bridge_cover : (ends (bridges M z)).Perm (junctions M z) := by
  have hp := bag_eq.mpr ((ranges M z).map (dataSide M z))
  rw [List.map_append,bag_app] at hp
  have hs := replace_three (Slots.span M z) (borrow M z) (span_big M z)
  change bag ((List.range (Slots.span M z)).map (dataSide M z)) + _ = _ at hs
  rw [←hp] at hs
  apply bag_eq.mp
  rw [bridges,ends_append,bag_app,bag_eq.mpr (ground_ranges M z)]
  apply add_right_cancel (b := bag (taps.map (terminal (borrow M z))))
  rw [add_assoc,harness_all]
  change _ = bag (contacts M z ++ ((markers M z).map ((board M z).pos 0) ++ bankPins M z)) + _
  rw [bag_app,bag_app,contacts]
  have shuffle (a b c d e : Bag) : a + (b + c + d + e) = a + b + e + (c+d) := by ac_rfl
  rw [shuffle,hs]
  ac_rfl

theorem assembled : Pairing.Layout (frame M z).ends (skeleton M z) (bridges M z) :=
  cover M z (bridge_cover M z)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.assembled
