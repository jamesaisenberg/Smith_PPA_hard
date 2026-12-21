import ShortLabelCost

/-! Polynomial-time construction of the full addressed command word. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits
open Pairing.Net (Gate encGate encGates)
open _root_.SmithOdd.Tape (rename Names rename_poly)
open SelectorBlock.Interval (shift)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {i : α → ℕ} {Q : α → List Gate}

def decodeWord (q : Visits.Code) : Wiring :=
  if q.2.1 then [link Fast.routes q.2.2.2.2]
  else if q.2.2.2.2 then route Fast.routes q.2.2.2.1
  else retreat Fast.routes q.2.2.2.1

theorem code_word (a : Action) : decodeWord (Visits.code a) = localWord a := by
  cases a <;> rfl

theorem decodeWord_poly : ComputableInPolyTime decodeWord encVisit encEdgeList := by
  let f := fun q : Bool × Bool × Bool =>
    if q.1 then [link Fast.routes q.2.2]
    else if q.2.2 then route Fast.routes q.2.1
    else retreat Fast.routes q.2.1
  have h := ComputableInPolyTime.id' (encIn := encVisit)
  exact (ComputableInPolyTime.of_finite f).comp
    (h.snd'.fst'.prod (h.snd'.snd'.snd'.fst'.prod h.snd'.snd'.snd'.snd'))

theorem shift_poly (hi : ComputableInPolyTime i enc encNat) :
    Names enc (fun x => shift (i x)) := by
  have hx := ComputableInPolyTime.snd enc encNat
  exact ite_decide (hx.decide_eq' (.const 0)) (.const 0)
    ((hi.comp (.fst _ _)).binary_add' hx)

variable (M : Networks)

theorem frame_poly : ComputableInPolyTime (framed M) encKnown encScript := by
  have e (z : Known) : framed M z = ((program M z).map labelCode).flatMap
      (fun j => visit (left M z j.1) (left M z j.1 + 26)
        (rename (shift (left M z j.1)) (decodeWord j.2))) := by
    simp only [framed,indexed,List.flatMap_map,emit,labelCode,code_word]
  change ComputableInPolyTime (fun z => framed M z) encKnown encScript
  simp_rw [e]
  have hj := ComputableInPolyTime.snd encKnown encLabeled
  have ha := left_poly M (.fst _ _) hj.fst'
  exact flatMapWithInput (labeled_poly M)
    (visit_poly ha (ha.binary_add' (.const 26))
      (rename_poly (shift_poly ha) (decodeWord_poly.comp hj.snd')))

abbrev encMode := encProd encBool encBool
def mode : Option Bool → Bool × Bool
  | none => (false,false)
  | some b => (true,b)
def decodeMode (m : Bool × Bool) : Option Bool := if m.1 then some m.2 else none

theorem mode_round (d : Option Bool) : decodeMode (mode d) = d := by cases d <;> rfl

def tagCell (c : Cell) := (c.1.1,mode c.2)
abbrev encTag := encProd encNat encMode
abbrev encTags := encList encTag

theorem cell_poly (hq : ComputableInPolyTime Q enc encGates) (d : Option Bool) :
    ComputableInPolyTime (fun z => (cells writer d (Q z)).map tagCell) enc encTags ∧
    ComputableInPolyTime (fun z => (cells blanker d (Q z)).map tagCell) enc encTags := by
  simp only [cells,List.map_map,Function.comp_def,tagCell,writer,blanker]
  have h := ComputableInPolyTime.id' (encIn := encGate)
  exact ⟨(ComputableInPolyTime.map ((mainKey_poly h.fst').prod (.const _))).comp hq,
    (ComputableInPolyTime.map ((zeroKey_poly h.fst').prod (.const _))).comp hq⟩

theorem init_poly :
    ComputableInPolyTime (fun z => (initList M z).map tagCell) encKnown encTags := by
  simp only [initList,List.map_append,List.map_cons,List.map_nil,tagCell,X,Y,V,L,C]
  exact ((((((ComputableInPolyTime.const _).listAppend' (cell_poly (F_poly M) off).1).listAppend'
    (cell_poly (F_poly M) on).2).listAppend' (cell_poly (frontGates_poly M).2 off).1).listAppend'
    (cell_poly (frontGates_poly M).2 off).2).listAppend'
    (cell_poly (LG_poly M) on).1).listAppend' (cell_poly (LG_poly M) off).2

theorem mode_poly {Z : α → Known} (hz : ComputableInPolyTime Z enc encKnown)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => mode (modes M (Z x) (i x))) enc encMode := by
  have he (A : List Cell) (i : ℕ) : mode (modesOf A i) =
      ((A.map tagCell).map Prod.snd).getD (((A.map tagCell).map Prod.fst).idxOf i) (mode none) := by
    simp only [modesOf,keys,List.getD_eq_getElem?_getD,List.map_map,
      Function.comp_def,tagCell,List.getElem?_map]
    cases A[(A.map (fun c => c.1.1)).idxOf i]? <;> rfl
  simp only [modes,he]
  have h := (init_poly M).comp hz
  exact listGetDWithInput ((ComputableInPolyTime.map (.snd _ _)).comp h)
    (idxOfWithInput ((ComputableInPolyTime.map (.fst _ _)).comp h) hi) _

theorem piece_poly {Z : α → Known} (hz : ComputableInPolyTime Z enc encKnown)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => piece M (Z x) (modes M (Z x)) (i x)) enc encEdgeList := by
  have ha := left_poly M hz hi
  have hb : Names enc (fun x => localName (left M (Z x) (i x))) := by
    have hx := ComputableInPolyTime.snd enc encNat
    exact ite_decide (hx.decide_eq' (.const 0)) (ha.comp (.fst _ _)) hx
  have h : ComputableInPolyTime (fun d => localState (decodeMode d)) encMode encEdgeList :=
    .of_finite _
  have hc := h.comp (mode_poly M hz hi)
  change ComputableInPolyTime (fun x => localState (decodeMode (mode (modes M (Z x) (i x)))))
    enc encEdgeList at hc
  simp only [mode_round] at hc
  exact rename_poly hb (rename_poly (shift_poly ha) hc)

theorem input_poly : ComputableInPolyTime (input M) encKnown encEdgeList := by
  have h := span_poly M
  have hs : ComputableInPolyTime (fun z => [(0,1),(span M z-2,span M z-1)]) encKnown encEdgeList := by
    have ht := h.binary_sub' (.const 2)
    have hu := h.binary_sub' (.const 1)
    fun_prop
  exact hs.listAppend' (flatMapWithInput (tableKey_poly M) (piece_poly M (.fst _ _) (.snd _ _)))

theorem commands_poly : ComputableInPolyTime (commands M) encKnown encEdgeList :=
  compile_poly (input_poly M) (frame_poly M)

end SmithOdd.Short.Slots
#print axioms SmithOdd.Short.Slots.commands_poly
