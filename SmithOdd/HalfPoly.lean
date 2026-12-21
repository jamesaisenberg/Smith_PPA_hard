module

public import SmithOdd.HalfPublic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section


/-! Gate expansion by enumerating prefixes. -/
namespace SmithOdd.Pairing.Net
open Block Schedule Script Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def emptyGate : Gate := (0,cold,cold)

theorem writes_eq (C : List Spec) (G : List Gate) : writes C G =
    (List.range G.length).map fun i =>
      send (C ++ eqs (G.take i)) (G.getD i emptyGate) (G.drop (i+1)) := by
  induction G generalizing C with
  | nil => rfl
  | cons g R ih =>
    simp only [writes,ih,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,List.take_zero,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero,
      List.getD_cons_succ,List.take_succ_cons,eqs,List.map_nil,List.append_nil,
      List.append_assoc,List.cons_append,List.nil_append]

variable {α : Type} {enc : α ↪ List Bool} {g : α → Gate} {G : α → List Gate}
    {C : α → List Spec} {a b : α → ℕ} {f : α → Lit} {q : α → Spec} {L : α → List Step}

theorem equation_poly (hg : ComputableInPolyTime g enc encGate) :
    ComputableInPolyTime (fun x => equation (g x)) enc encSpec :=
  .prod (.const Block.write) (hg.snd'.fst'.prod (hg.snd'.snd'.prod (hg.fst'.prod (.const false))))

theorem eqs_poly (hg : ComputableInPolyTime G enc encGates) :
    ComputableInPolyTime (fun x => eqs (G x)) enc encSpecs :=
  (ComputableInPolyTime.map (equation_poly .id')).comp hg

theorem zeros_poly (hg : ComputableInPolyTime G enc encGates) :
    ComputableInPolyTime (fun x => zeros (G x)) enc encSpecs := by
  have hy := (ComputableInPolyTime.id' (encIn := encNat)).prod (.const false (encOut := encBool))
  exact (ComputableInPolyTime.map (.prod (.const test) (hy.prod (hy.prod hy)))).comp
    ((ComputableInPolyTime.map (.fst _ _)).comp hg)

theorem send_poly (hc : ComputableInPolyTime C enc encSpecs)
    (ht : ComputableInPolyTime g enc encGate) (hg : ComputableInPolyTime G enc encGates) :
    ComputableInPolyTime (fun x => send (C x) (g x) (G x)) enc encStep :=
  ht.fst'.prod ((hc.listAppend' (zeros_poly hg)).prod ((equation_poly ht).prod (.const false)))

theorem writes_poly (hc : ComputableInPolyTime C enc encSpecs)
    (hg : ComputableInPolyTime G enc encGates) :
    ComputableInPolyTime (fun x => writes (C x) (G x)) enc encSteps := by
  simp_rw [writes_eq]
  have hi := ComputableInPolyTime.snd enc encUnary
  have hx := ComputableInPolyTime.fst enc encUnary
  have he := hg.comp hx
  exact mapWithInput (ComputableInPolyTime.range.comp ((length_list encGate).comp hg))
    (send_poly ((hc.comp hx).listAppend' (eqs_poly (listTakeWithInput he hi)))
      (listGetDWithInput he hi emptyGate) (listDropWithInput he (hi.unary_add' (.const 1))))

theorem negate_poly (hf : ComputableInPolyTime f enc encLit) :
    ComputableInPolyTime (fun x => Block.neg (f x)) enc encLit :=
  hf.fst'.prod ((ComputableInPolyTime.of_finite Bool.not).comp hf.snd')

theorem clause_poly (hf : ComputableInPolyTime f enc encLit)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) (j : Bool) :
    ComputableInPolyTime (fun x => clause (f x) (a x) (b x) j) enc encSpec :=
  .prod (.const test) ((negate_poly hf).prod ((ha.prod (.const (!j))).prod (hb.prod (.const j))))

theorem check_poly (hc : ComputableInPolyTime C enc encSpecs)
    (hq : ComputableInPolyTime q enc encSpec) :
    ComputableInPolyTime (fun x => check (C x) (q x)) enc encStep :=
  .prod (.const 0) (hc.prod (hq.prod (.const false)))

theorem half_poly (hc : ComputableInPolyTime C enc encSpecs)
    (hf : ComputableInPolyTime f enc encLit)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hg : ComputableInPolyTime G enc encGates) :
    ComputableInPolyTime (fun x => half (C x) (f x) (a x) (b x) (G x)) enc encSteps := by
  have hq := clause_poly hf ha hb false
  have hr := clause_poly hf ha hb true
  have hz := hc.listAppend' (zeros_poly hg)
  have hc' : ComputableInPolyTime (fun x => choose (C x ++ zeros (G x)) (b x)) enc encStep :=
    hb.prod (hz.prod (.const (stop,true)))
  have h1 := check_poly hz hq
  have h2 := check_poly (C := fun x => clause (f x) (a x) (b x) false :: (C x ++ zeros (G x)))
    (by fun_prop) hr
  have hw := writes_poly (C := fun x => clause (f x) (a x) (b x) true ::
    clause (f x) (a x) (b x) false :: C x) (by fun_prop) hg
  simp only [half]; fun_prop

theorem undo_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => Script.undo (L x)) enc encSteps := by
  have h := ComputableInPolyTime.id' (encIn := encStep)
  exact (ComputableInPolyTime.map (h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod
    ((ComputableInPolyTime.of_finite Bool.not).comp h.snd'.snd'.snd'))))).comp
      ((listReverse encStep).comp hl)

end SmithOdd.Pairing.Net
