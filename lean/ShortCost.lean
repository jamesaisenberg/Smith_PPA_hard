import ShortCommands

/-! Uniform generation of the actual compact visit list. Each visit is a
tuple containing four literals, a tag, a target or zero, and two mode bits.
Guards are not part of this encoding. -/
namespace SmithOdd.Short.Visits
open Cslib.Complexity Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Steps
open Pairing.Net (Gate encGate encGates names)
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encSel := encProd encLit (encProd encLit (encProd encLit encLit))
abbrev encSelectors := encList encSel
abbrev Code := Sel × Bool × ℕ × Bool × Bool
abbrev encVisit := encProd encSel (encProd encBool (encProd encNat (encProd encBool encBool)))
abbrev encVisits := encList encVisit

def code : Action → Code
  | .route (b,r) d => (b,false,0,r,d)
  | .center b i d => (b,true,i,false,d)

def unpack (q : Code) : Action := if q.2.1 then .center q.1 q.2.2.1 q.2.2.2.2
  else .route (q.1,q.2.2.2.1) q.2.2.2.2

theorem decode (a : Action) : unpack (code a) = a := by cases a <;> rfl

theorem decode_list (P : List Action) : (P.map code).map unpack = P := by
  simp [List.map_map,Function.comp_def,decode]

def reverseCode (q : Code) : Code := (q.1,q.2.1,q.2.2.1,q.2.2.2.1,!q.2.2.2.2)
theorem reverse_code (a : Action) : code (inv a) = reverseCode (code a) := by cases a <;> rfl

variable {α : Type} {enc : α ↪ List Bool}
  {g : α → Gate} {Q : α → List Gate} {P : α → List Action}

theorem wr_poly (hg : ComputableInPolyTime g enc encGate) :
    ComputableInPolyTime (fun z => wr (g z)) enc encSel :=
  .prod (.const Pairing.Script.hot) (hg.snd'.fst'.prod
    ((Net.Code.neg_poly hg.snd'.snd').prod (hg.fst'.prod (.const false))))

theorem zr_poly {j : α → ℕ} (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun z => zr (j z)) enc encSel :=
  .prod (.const Pairing.Script.hot) (.prod (.const Pairing.Script.hot)
    (.prod (.const Pairing.Script.hot) (hj.prod (.const false))))

theorem reverse_poly (hp : ComputableInPolyTime (fun z => (P z).map code) enc encVisits) :
    ComputableInPolyTime (fun z => (reverse (P z)).map code) enc encVisits := by
  have he (p : List Action) :
      (reverse p).map code = (p.map code).reverse.map reverseCode := by
    simp [reverse,List.map_map,Function.comp_def,reverse_code]
  simp_rw [he]
  have h := ComputableInPolyTime.id' (encIn := encVisit)
  exact (ComputableInPolyTime.map (h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod
    (h.snd'.snd'.snd'.fst'.prod
      ((ComputableInPolyTime.of_finite Bool.not).comp h.snd'.snd'.snd'.snd')))))).comp
      ((listReverse encVisit).comp hp)

theorem writes_poly (hq : ComputableInPolyTime Q enc encGates) :
    ComputableInPolyTime (fun z => (writesV (Q z)).map code) enc encVisits := by
  simp only [writesV,List.map_flatMap,List.map_cons,List.map_nil,code,enter,leave]
  apply flatMapWithInput hq
  have hg := ComputableInPolyTime.snd enc encGate
  have hm := wr_poly hg
  have hz := zr_poly hg.fst'
  fun_prop

variable (M : Networks)

theorem xSel_poly : ComputableInPolyTime (beginX M) encKnown encSel :=
  .prod (.const Pairing.Script.cold) (((wireA_poly M).prod (.const false)).prod
    (((y_poly M).prod (.const false)).prod ((x_poly M).prod (.const false))))

theorem ySel_poly : ComputableInPolyTime (chooseY M) encKnown encSel :=
  ((wireA_poly M).prod (.const false)).prod (((wireT_poly M).prod (.const false)).prod
    (((x_poly M).prod (.const false)).prod ((y_poly M).prod (.const false))))

theorem veto_poly : ComputableInPolyTime (veto M) encKnown encSel :=
  .prod (.const Pairing.Script.hot) ((Book.port_poly (DL_poly M) 3).prod
    (((x_poly M).prod (.const true)).prod (.const Pairing.Script.cold)))

theorem check_poly : ComputableInPolyTime (check M) encKnown encSel :=
  .prod (.const Pairing.Script.hot) (.prod (.const Pairing.Script.hot)
    (.prod (.const Pairing.Script.cold) (Book.port_poly (DL_poly M) 0)))

theorem cSel_poly : ComputableInPolyTime (finishC M) encKnown encSel :=
  .prod (.const Pairing.Script.cold) ((Book.port_poly (DR_poly M) 0).prod
    (.const (Pairing.Script.cold,(1,false))))

theorem front_poly :
    ComputableInPolyTime (fun z => (front M z).map code) encKnown encVisits := by
  have ha := xSel_poly M
  have hb := ySel_poly M
  have hc := veto_poly M
  have hx := x_poly M
  have hy := y_poly M
  simp only [front,List.map_cons,List.map_nil,code,enter,leave,fire,cx,cy,cv]
  fun_prop

theorem blocks_poly : ComputableInPolyTime (blocks M) encKnown encSelectors := by
  have hq := (F_poly M).listAppend' (G_poly M)
  have hl := (ComputableInPolyTime.map (wr_poly .id')).comp hq
  have hr := (ComputableInPolyTime.map (zr_poly .id')).comp
    ((ComputableInPolyTime.map (.fst encNat (encProd encLit encLit))).comp hq)
  have ha := xSel_poly M
  have hb := check_poly M
  have hc := cSel_poly M
  have hd := veto_poly M
  have he := ySel_poly M
  unfold blocks names
  fun_prop

theorem frontGates_poly :
    ComputableInPolyTime (F0 M) encKnown encGates ∧ ComputableInPolyTime (G0 M) encKnown encGates := by
  have hF : ComputableInPolyTime (fun z => (F0 M z).length) encKnown encUnary := by
    simp only [F0,Record.field,List.length_append,List.length_map,List.length_range]
    exact (((ComputableInPolyTime.const 1).unary_add' field_poly).unary_add' field_poly).unary_add'
      field_poly
  have hG : ComputableInPolyTime (fun z => (G0 M z).length) encKnown encUnary := by
    simp only [G0,Record.field,List.length_append,List.length_map,List.length_range]
    exact field_poly.unary_add' field_poly
  constructor
  · simpa [F] using listTakeWithInput (F_poly M) hF
  · simpa [G] using listTakeWithInput (G_poly M) hG

theorem gate_route_poly (hq : ComputableInPolyTime Q enc encGates) (d : Bool) :
    ComputableInPolyTime (fun z => ((mains (Q z)).map (fun a => Action.route a d)).map code)
      enc encVisits := by
  simp only [mains,List.map_map,Function.comp_def,code]
  exact (ComputableInPolyTime.map ((wr_poly .id').prod (.const (false,0,true,d)))).comp hq

theorem middle_poly :
    ComputableInPolyTime (fun z => (middle M z).map code) encKnown encVisits := by
  have hf := gate_route_poly (frontGates_poly M).1 false
  have hg := gate_route_poly (frontGates_poly M).2 true
  have ha := cSel_poly M
  have hb := ySel_poly M
  have hc := veto_poly M
  have hd := check_poly M
  simp only [middle,addChecks,removeChecks,List.map_append,List.map_cons,List.map_nil,
    enter,leave,code]
  fun_prop

theorem script_poly :
    ComputableInPolyTime (fun z => (script M z).map code) encKnown encVisits := by
  have hq : ComputableInPolyTime (fun z => ((fire (cc M z)) :: writesV (G M z)).map code)
      encKnown encVisits := by
    have hg := writes_poly (G_poly M)
    have hc := cSel_poly M
    simp only [List.map_cons,cc,fire,code]
    fun_prop
  simp only [script,List.map_append]
  exact (((front_poly M).listAppend' (writes_poly (F_poly M))).listAppend'
    (middle_poly M)).listAppend' (reverse_poly hq)

end SmithOdd.Short.Visits
#print axioms SmithOdd.Short.Visits.script_poly
