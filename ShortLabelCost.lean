module

public import ShortGlobal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

/-! Uniform generation of the labeled visit stream, including all slot keys. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits
open Pairing.Net (Gate encGate encGates)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encLabeled := encProd encNat encVisit
abbrev encStream := encList encLabeled
def labelCode (j : Job) := (j.1,code j.2)

variable {α : Type} {enc : α ↪ List Bool}
  {i : α → ℕ} {g : α → Gate} {Q : α → List Gate} {p : α → List Job}

theorem mainKey_poly (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => mainKey (i x)) enc encNat :=
  (ComputableInPolyTime.const 5).binary_add' ((ComputableInPolyTime.const 2).binary_mul' hi)

theorem zeroKey_poly (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => zeroKey (i x)) enc encNat :=
  (ComputableInPolyTime.const 6).binary_add' ((ComputableInPolyTime.const 2).binary_mul' hi)

theorem sweep_poly (hq : ComputableInPolyTime Q enc encGates) :
    ComputableInPolyTime (fun z => ((Q z).flatMap gateJob).map labelCode) enc encStream := by
  simp only [List.map_flatMap,gateJob,List.map_cons,List.map_nil,labelCode,Visits.code,load,drop,turn,
    writer,blanker,enter,leave]
  apply flatMapWithInput hq
  have hg := ComputableInPolyTime.snd enc encGate
  have hm := wr_poly hg
  have hz := zr_poly hg.fst'
  have hi := mainKey_poly hg.fst'
  have hj := zeroKey_poly hg.fst'
  fun_prop

theorem backward_poly (hp : ComputableInPolyTime (fun z => (p z).map labelCode) enc encStream) :
    ComputableInPolyTime (fun z => (reverseJobs (p z)).map labelCode) enc encStream := by
  have he (q : List Job) : (reverseJobs q).map labelCode =
      (q.map labelCode).reverse.map (fun j => (j.1,reverseCode j.2)) := by
    simp [reverseJobs,List.map_map,Function.comp_def,backJob,labelCode,reverse_code]
  simp_rw [he]
  have hi := ComputableInPolyTime.id' (encIn := encLabeled)
  have h := hi.snd'
  exact (ComputableInPolyTime.map (hi.fst'.prod (h.fst'.prod (h.snd'.fst'.prod
    (h.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.fst'.prod
      ((ComputableInPolyTime.of_finite Bool.not).comp h.snd'.snd'.snd'.snd'))))))).comp
      ((listReverse encLabeled).comp hp)

variable (M : Networks)

theorem pFront_poly :
    ComputableInPolyTime (fun z => (pFront M z).map labelCode) encKnown encStream := by
  have hx := x_poly M
  have hy := y_poly M
  have ha := xSel_poly M
  have hb := ySel_poly M
  have hc := veto_poly M
  simp only [pFront,load,drop,turn,X,Y,V,List.map_cons,List.map_nil,labelCode,Visits.code,enter,leave]
  fun_prop

theorem load_gate_poly (hq : ComputableInPolyTime Q enc encGates) (d : Bool) :
    ComputableInPolyTime (fun z => ((Q z).map (fun g =>
      ((writer g).1,Action.route ((writer g).2,true) d))).map labelCode) enc encStream := by
  simp only [List.map_map,Function.comp_def,writer,labelCode,Visits.code]
  have hg := ComputableInPolyTime.id' (encIn := encGate)
  exact (ComputableInPolyTime.map ((mainKey_poly hg.fst').prod ((wr_poly hg).prod
    (.const (false,0,true,d))))).comp hq

theorem pSwitch_poly :
    ComputableInPolyTime (fun z => (pSwitch M z).map labelCode) encKnown encStream := by
  have hf := load_gate_poly (frontGates_poly M).1 false
  have hg := load_gate_poly (frontGates_poly M).2 true
  have ha := cSel_poly M
  have hb := ySel_poly M
  have hc := veto_poly M
  have hd := check_poly M
  simp only [pSwitch,load,drop,C,Y,V,L,List.map_append,List.map_cons,List.map_nil,
    enter,leave,labelCode,Visits.code]
  fun_prop

theorem labeled_poly :
    ComputableInPolyTime (fun z => (program M z).map labelCode) encKnown encStream := by
  have hq : ComputableInPolyTime (fun z =>
      (turn (C M z) 1 false :: (G M z).flatMap gateJob).map labelCode) encKnown encStream := by
    have hg := sweep_poly (G_poly M)
    have hc := cSel_poly M
    simp only [List.map_cons,C,turn,labelCode,Visits.code]
    fun_prop
  simp only [program,List.map_append]
  exact (((pFront_poly M).listAppend' (sweep_poly (F_poly M))).listAppend'
    (pSwitch_poly M)).listAppend' (backward_poly hq)

theorem tableKey_poly :
    ComputableInPolyTime (fun z => (table M z).map Prod.fst) encKnown encKeys := by
  have hq := (F_poly M).listAppend' (G_poly M)
  have hg := ComputableInPolyTime.id' (encIn := encGate)
  have hm := (ComputableInPolyTime.map (mainKey_poly hg.fst')).comp hq
  have hz := (ComputableInPolyTime.map (zeroKey_poly hg.fst')).comp hq
  have e (z : Known) : (table M z).map Prod.fst = [4,0,1,2,3] ++
      (F M z ++ G M z).map (fun g => mainKey g.1) ++
      (F M z ++ G M z).map (fun g => zeroKey g.1) := by
    simp only [table,List.map_append,List.map_map]; rfl
  simp_rw [e]
  exact ((ComputableInPolyTime.const _).listAppend' hm).listAppend' hz

theorem left_poly {Z : α → Known} (hz : ComputableInPolyTime Z enc encKnown)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => left M (Z x) (i x)) enc encNat :=
  (ComputableInPolyTime.const 2).binary_add' ((ComputableInPolyTime.const 26).binary_mul'
    (unary_to_binary.comp (idxOfWithInput ((tableKey_poly M).comp hz) hi)))

theorem span_poly : ComputableInPolyTime (span M) encKnown encNat := by
  have hn := (length_list encNat).comp (tableKey_poly M)
  change ComputableInPolyTime (fun z => ((table M z).map Prod.fst).length) encKnown encUnary at hn
  simp only [List.length_map] at hn
  exact (ComputableInPolyTime.const 4).binary_add'
    ((ComputableInPolyTime.const 26).binary_mul' (unary_to_binary.comp hn))

end SmithOdd.Short.Slots
