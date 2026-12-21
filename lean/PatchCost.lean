import ReadCost
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected Steps Visits Short.Tape
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.SmithOdd.Tape (Names enumerate lookup rename_poly)

variable (M : Networks)
theorem fixedData_cost : ComputableInPolyTime fixedData encRead encEdgeList := by
  have hx := ComputableInPolyTime.fst encNat Block.encLit
  have hs := (ComputableInPolyTime.snd encNat Block.encLit).snd'
  unfold fixedData signal
  fun_prop

theorem ground_cost : ComputableInPolyTime (ground M) encKnown encEdgeList := by
  have hz := (channel_cost M).comp ((ComputableInPolyTime.id' (encIn := encKnown)).prod (.const 0))
  exact rename_poly (side_cost M) ((spacers_cost M).listAppend'
    (flatMapWithInput (f := fun _ => fixedData) hz (fixedData_cost.comp (.snd _ _))))

abbrev byIndex (f : Networks → Known → ℕ → Pairing.Wiring) (M : Networks) :=
  ComputableInPolyTime (fun q : Known × ℕ => f M q.1 q.2) encIndex encEdgeList

theorem plugs_cost : ComputableInPolyTime plugs encNat encEdgeList := by
  have h9 := lookup terminal_cost (.id' (encIn := encNat)) (.const 9)
  have h11 := lookup terminal_cost (.id' (encIn := encNat)) (.const 11)
  have h13 := lookup terminal_cost (.id' (encIn := encNat)) (.const 13)
  unfold plugs
  fun_prop

variable {α : Type} {enc : α ↪ List Bool} {I Y x : α → ℕ} {s v : α → Bool}

theorem ctl_cost (hi : ComputableInPolyTime I enc encNat) (hs : ComputableInPolyTime s enc encBool)
    (hv : ComputableInPolyTime v enc encBool) :
    ComputableInPolyTime (fun z => ctl (I z) (s z) (v z)) enc encEdgeList := by
  have ht : Names enc (fun z => terminal (I z)) :=
    terminal_cost.comp ((hi.comp (.fst _ _)).prod (.snd _ _))
  have he : ComputableInPolyTime (fun z => signal 7 (v z)) enc encEdgeList :=
    (of_finite (signal 7)).comp hv
  exact ite_decide hs (plugs_cost.comp hi) (rename_poly ht he)

theorem focus_cost (hi : ComputableInPolyTime I enc encNat) (hs : ComputableInPolyTime s enc encBool) :
    ComputableInPolyTime (fun z => focus (I z) (s z)) enc Double.encTour := by
  have hh : ComputableInPolyTime (fun z => [2,3,4,5,6,if s z then 7 else 13]) enc Double.encTour :=
    (of_finite (fun b : Bool => [2,3,4,5,6,if b then 7 else 13])).comp hs
  exact mapWithInput (f := fun z => terminal (I z)) hh
    (terminal_cost.comp ((hi.comp (.fst _ _)).prod (.snd _ _)))

theorem tie_cost (hy : ComputableInPolyTime Y enc encNat)
    (hi : ComputableInPolyTime I enc encNat) (hx : ComputableInPolyTime x enc encNat)
    (hs : ComputableInPolyTime s enc encBool) (hv : ComputableInPolyTime v enc encBool) :
    ComputableInPolyTime (fun z => tie (Y z) (I z) (x z) (s z) (v z)) enc encEdgeList := by
  have ht := six_cost (hx.binary_add' (.const 19)) (.const false) (.const true)
  have hd := mapWithInput (f := fun z => dataPin (Y z)) ht
    (dataPin_cost.comp ((hy.comp (.fst _ _)).prod (.snd _ _)))
  exact (ctl_cost hi hs hv).listAppend' ((ComputableInPolyTime.zip encNat encNat).comp
    ((focus_cost hi hs).prod hd))

theorem ties_cost : byIndex ties M := by
  have hx := ComputableInPolyTime.fst encKnown encNat
  have hi := ComputableInPolyTime.snd encKnown encNat
  exact tie_cost ((borrow_cost M).comp hx) (mark_poly M) (offset_cost M)
    (hi.decide_eq' ((y_poly M).comp hx)) (fixed_cost M)

theorem extra_pins_cost {n : α → ℕ} (hi : ComputableInPolyTime I enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) : ComputableInPolyTime
      (fun z => (List.range' 14 (6*n z)).map (terminal (I z))) enc Double.encTour := by
  have ht := enumerate ((ComputableInPolyTime.const 6).unary_mul' hn)
  simp only [List.range'_eq_map_range]
  have hp := (ComputableInPolyTime.map ((ComputableInPolyTime.const 14).binary_add'
    (.id' (encIn := encNat)))).comp ht
  exact mapWithInput (f := fun z => terminal (I z)) hp
    (terminal_cost.comp ((hi.comp (.fst _ _)).prod (.snd _ _)))

theorem extensions_cost : byIndex extensions M := by
  have hx := ComputableInPolyTime.fst encKnown encNat
  have h := ComputableInPolyTime.fst encIndex encNat
  have ha := extra_pins_cost (mark_poly M) ((length_list encRead).comp (others_cost M))
  have hb := mapWithInput (f := fun z : Known × ℕ => dataSide M z.1) (cables_cost M)
    ((side_cost M).comp (h.fst'.prod (.snd _ _)))
  exact (ComputableInPolyTime.zip encNat encNat).comp (ha.prod hb)

theorem lead_cost : ComputableInPolyTime (fun q : Known × ℕ => lead M q.1 q.2)
    encIndex Hub.encPair :=
  ((shape_cost M).sized.pos (.fst _ _) (.const 0) (mark_poly M)).prod
    (lookup terminal_cost (mark_poly M) (.const 1))

theorem bridges_cost : ComputableInPolyTime (bridges M) encKnown encEdgeList :=
  (ground_cost M).listAppend' (flatMapWithInput (f := harness M) (ids_cost M)
    ((cons Hub.encPair).comp ((lead_cost M).prod ((ties_cost M).listAppend' (extensions_cost M)))))

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.bridges_cost
