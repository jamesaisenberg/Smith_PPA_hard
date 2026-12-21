import Patch
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected Steps Visits Short.Tape
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.SmithOdd.Tape (Names enumerate lookup rename_poly)
abbrev encRead := encProd encNat Block.encLit
abbrev encReads := encList encRead
abbrev encIndex := encProd encKnown encNat

variable (M : Networks)

theorem ids_cost : ComputableInPolyTime (ids M) encKnown Double.encTour := by
  unfold ids
  simp only [Net.window,List.range'_eq_map_range]
  exact (ComputableInPolyTime.map ((ComputableInPolyTime.const 1).binary_add'
    (.id' (encIn := encNat)))).comp (enumerate (size_poly M))

theorem four_cost {α : Type} {enc : α ↪ List Bool} {x : α → ℕ} {b : α → Sel}
    (hx : ComputableInPolyTime x enc encNat) (hb : ComputableInPolyTime b enc encSel) :
    ComputableInPolyTime (fun z => four (x z) (b z)) enc encReads := by
  have h1 := hb.fst'
  have h2 := hb.snd'.fst'
  have h3 := hb.snd'.snd'.fst'
  have h4 := hb.snd'.snd'.snd'
  unfold four
  fun_prop

theorem allReads_cost : ComputableInPolyTime (allReads M) encKnown encReads := by
  let cold : Sel := (Script.cold,Script.cold,Script.cold,Script.cold)
  have h0 (z : Known) : allReads M z =
      (keys M z).flatMap (fun i => four (Slots.left M z i)
        ((blocks M z).getD (Slots.addr M z i) cold)) := by
    apply List.flatMap_congr
    intro i hi
    have hk := Slots.addr_bound (M := M) (z := z) hi
    have hh : Slots.addr M z i < (blocks M z).length := by
      rw [← Slots.table_eq,List.length_map]; exact hk
    simp [atKey,Slots.resolve,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
  rw [show allReads M = _ from funext h0]
  apply flatMapWithInput (Slots.tableKey_poly M)
  have hx := ComputableInPolyTime.fst encKnown encNat
  have hi := ComputableInPolyTime.snd encKnown encNat
  exact four_cost (Slots.left_poly M hx hi) (listGetDWithInput ((blocks_poly M).comp hx)
    (idxOfWithInput ((Slots.tableKey_poly M).comp hx) hi) cold)

theorem channel_cost : ComputableInPolyTime (fun q : Known × ℕ => channel M q.1 q.2)
    encIndex encReads := by
  have hx := ComputableInPolyTime.fst encKnown encNat
  have hn := ComputableInPolyTime.fst encIndex encRead
  have hs := ComputableInPolyTime.snd encIndex encRead
  have he (i j : ℕ) : (i == j) = decide (i = j) := by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  simp only [channel,select,he]
  exact filterWithInput ((allReads_cost M).comp hx) (hs.snd'.fst'.decide_eq' hn.snd')

theorem others_cost : ComputableInPolyTime (fun q : Known × ℕ => others M q.1 q.2)
    encIndex encReads := by
  have hx := ComputableInPolyTime.fst encIndex encRead
  have hs := ComputableInPolyTime.snd encIndex encRead
  have hl := (offset_cost M).comp hx
  unfold others before after
  exact ((listReverse encRead).comp (filterWithInput (channel_cost M)
    (hs.fst'.binary_lt' hl))).listAppend' (filterWithInput (channel_cost M)
    ((hl.binary_add' (.const 26)).binary_lt' hs.fst'))

theorem fixed_cost : ComputableInPolyTime (fun q : Known × ℕ => fixedBit M q.1 q.2)
    encIndex encBool := by
  have hi := ComputableInPolyTime.snd encKnown encNat
  have hx := (x_poly M).comp (ComputableInPolyTime.fst encKnown encNat)
  unfold fixedBit
  have h1 := hi.decide_eq' hx
  fun_prop

theorem borrow_cost : ComputableInPolyTime (borrow M) encKnown encNat :=
  lookup (mark_poly M) .id' (y_poly M)

theorem dataPin_cost : Names encNat dataPin := by
  have hx := ComputableInPolyTime.fst encNat encNat
  have hi := ComputableInPolyTime.snd encNat encNat
  exact ite_decide (hi.decide_eq' (.const 30)) (lookup terminal_cost hx (.const 8))
    (ite_decide (hi.decide_eq' (.const 32)) (lookup terminal_cost hx (.const 10))
      (ite_decide (hi.decide_eq' (.const 34)) (lookup terminal_cost hx (.const 12))
        (contact_cost.comp hi)))

theorem side_cost : Names encKnown (dataSide M) :=
  dataPin_cost.comp (((borrow_cost M).comp (ComputableInPolyTime.fst encKnown encNat)).prod (.snd _ _))

theorem pad_cost : ComputableInPolyTime (fun q : Known × ℕ => pad M q.1 q.2)
    encIndex Hub.encPair := by
  have hx := Slots.left_poly M (ComputableInPolyTime.fst encKnown encNat) (.snd _ _)
  exact (hx.binary_add' (.const 26)).prod (hx.binary_add' (.const 25))

theorem spacers_cost : ComputableInPolyTime (spacers M) encKnown encEdgeList := by
  have hx := mapWithInput (f := pad M) (Slots.tableKey_poly M) (pad_cost M)
  have hy := (Slots.span_poly M).binary_sub' (.const 1)
  unfold spacers keys
  fun_prop

theorem six_cost {α : Type} {enc : α ↪ List Bool} {x : α → ℕ} {a b : α → Bool}
    (hx : ComputableInPolyTime x enc encNat) (ha : ComputableInPolyTime a enc encBool)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun z => six (x z) (a z) (b z)) enc Double.encTour := by
  have hw : ComputableInPolyTime (fun z => six 0 (a z) (b z)) enc Double.encTour :=
    (of_finite (fun p : Bool × Bool => six 0 p.1 p.2)).comp (ha.prod hb)
  have he (z) : six (x z) (a z) (b z) = (six 0 (a z) (b z)).map (x z+·) := by
    simp [six,List.map_map,Function.comp_def]
  simp_rw [he]
  exact mapWithInput hw ((hx.comp (.fst _ _)).binary_add' (.snd _ _))

theorem cables_cost : ComputableInPolyTime
    (fun q : Known × ℕ => cables (offset M q.1 q.2) (others M q.1 q.2)) encIndex Double.encTour := by
  have hx := ComputableInPolyTime.fst encIndex encRead
  have hr := ComputableInPolyTime.snd encIndex encRead
  apply flatMapWithInput (others_cost M)
  exact six_cost hr.fst' (((offset_cost M).comp hx).binary_lt' hr.fst') hr.snd'.snd'

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.others_cost
#print axioms SmithOdd.Short.Geometry.cables_cost
