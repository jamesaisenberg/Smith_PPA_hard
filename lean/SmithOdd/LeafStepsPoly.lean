module

public import SmithOdd.LeafLegal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section

/-! Polynomial-time generation of both tapes and the guarded program.
Gate numbers use binary encoding and field lengths use unary encoding. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Turing.MultiTapeTM ComputableInPolyTime
variable (M : Books)

theorem stop_poly : ComputableInPolyTime (stop M) encKnown encUnary :=
  ((ComputableInPolyTime.const 0).unary_add' leftWidth_poly).unary_add' M.left.costK

theorem spanL_poly : ComputableInPolyTime (spanL M) encKnown encUnary :=
  (stop_poly M).unary_add' (.const 3)

theorem spanR_poly : ComputableInPolyTime (spanR M) encKnown encUnary :=
  rightWidth_poly.unary_add' M.right.costK

theorem wireA_poly : ComputableInPolyTime (A M) encKnown encNat :=
  unary_to_binary.comp ((stop_poly M).unary_add' (.const 1))

theorem wireT_poly : ComputableInPolyTime (T M) encKnown encNat :=
  unary_to_binary.comp ((stop_poly M).unary_add' (.const 2))

theorem x_poly : ComputableInPolyTime (x M) encKnown encNat :=
  unary_to_binary.comp ((spanL_poly M).unary_add' (.const 1))

theorem y_poly : ComputableInPolyTime (y M) encKnown encNat :=
  unary_to_binary.comp ((spanL_poly M).unary_add' (.const 2))

theorem DL_poly : ComputableInPolyTime (DL M) encKnown encData :=
  M.left.costD.comp (id'.prod (.const 0))

theorem DR_poly : ComputableInPolyTime (DR M) encKnown encData :=
  M.right.costD.comp (id'.prod (unary_to_binary.comp (spanL_poly M)))

theorem port_poly {d : Known → Data} (hd : ComputableInPolyTime d encKnown encData) (i : ℕ) :
    ComputableInPolyTime (fun z => port (d z) i) encKnown encLit :=
  listGetDWithInput hd.snd' (.const i) cold

theorem LG_poly : ComputableInPolyTime (LG M) encKnown encGates := by
  have hd := DL_poly M
  have ha := wireA_poly M
  have ht := wireT_poly M
  have hs := unary_to_binary.comp (spanL_poly M)
  have h1 := port_poly hd 1
  have h2 := port_poly hd 2
  unfold LG stamp
  fun_prop

theorem RG_poly : ComputableInPolyTime (RG M) encKnown encGates := (DR_poly M).fst'

theorem require_poly {f : Known → Lit} (h : ComputableInPolyTime f encKnown encLit) :
    ComputableInPolyTime (fun z => requireOne (f z)) encKnown encSpec :=
  .prod (.const test) ((negate_poly h).prod ((negate_poly h).prod (negate_poly h)))

theorem LC_poly : ComputableInPolyTime (LC M) encKnown encSpecs := by
  have ho := require_poly (port_poly (DL_poly M) 0)
  have he := eqs_poly (LG_poly M)
  unfold LC; fun_prop

theorem RC_poly : ComputableInPolyTime (RC M) encKnown encSpecs := by
  have ho := require_poly (port_poly (DR_poly M) 0)
  have he := eqs_poly (RG_poly M)
  unfold RC; fun_prop

theorem range_poly {s t : Known → ℕ} {L : Known → List Lit}
    (hs : ComputableInPolyTime s encKnown encNat)
    (ht : ComputableInPolyTime t encKnown encNat) (h : Bool)
    (hL : ComputableInPolyTime L encKnown encLits) :
    ComputableInPolyTime (fun z => field (s z) (size z.val) (t z) h (L z)) encKnown encGates := by
  have ha := ComputableInPolyTime.fst encKnown encUnary
  have hi := ComputableInPolyTime.snd encKnown encUnary
  have hx := ((hs.comp ha).binary_add' (.const 1)).binary_add' (unary_to_binary.comp hi)
  exact mapWithInput (ComputableInPolyTime.range.comp field_poly)
    (hx.prod (((ht.comp ha).prod (.const (!h))).prod
      (listGetDWithInput (hL.comp ha) hi cold)))

theorem copyL_poly : ComputableInPolyTime (copyL M) encKnown encGates := by
  have hd := listDropWithInput (DR_poly M).snd' (.const 1)
  have hn := unary_to_binary.comp field_poly
  have h1 : ComputableInPolyTime (fun _ => 1) encKnown encNat := .const 1
  exact ((range_poly h1 h1 false (listTakeWithInput hd field_poly)).listAppend'
    (range_poly (h1.binary_add' hn) h1 true (listDropWithInput hd field_poly))).listAppend'
      (LG_poly M)

theorem copyR_poly : ComputableInPolyTime (copyR M) encKnown encGates := by
  have hd := listDropWithInput (DL_poly M).snd' (.const 4)
  have he := listDropWithInput hd field_poly
  have hn := unary_to_binary.comp field_poly
  have ho := unary_to_binary.comp ((spanL_poly M).unary_add' (.const 3))
  have h1 : ComputableInPolyTime (fun z => [thirdGate M z]) encKnown encGates := by
    have hx := x_poly M
    have hy := y_poly M
    unfold thirdGate; fun_prop
  exact (((h1.listAppend' (range_poly ho ho true (listTakeWithInput hd field_poly))).listAppend'
    (range_poly (ho.binary_add' hn) (x_poly M) true (listTakeWithInput he field_poly))).listAppend'
    (range_poly ((ho.binary_add' hn).binary_add' hn) (y_poly M) true
      (listDropWithInput he field_poly))).listAppend' (RG_poly M)

theorem source_poly : ComputableInPolyTime (source M) encKnown encSpecs :=
  (LC_poly M).listAppend' (zeros_poly (copyR_poly M))

theorem needA_poly : ComputableInPolyTime (needA M) encKnown encSpec :=
  require_poly ((wireA_poly M).prod (.const false))

theorem allow_poly : ComputableInPolyTime (allow M) encKnown encSpec := by
  have ha := wireA_poly M
  have hx := x_poly M
  unfold allow; fun_prop

theorem first_poly : ComputableInPolyTime (first M) encKnown encStep := by
  have ha := needA_poly M
  have hx := x_poly M
  have hy := y_poly M
  have hs := source_poly M
  unfold first choose Net.zero; fun_prop

theorem pivot_poly : ComputableInPolyTime (pivot M) encKnown encStep := by
  have ha := needA_poly M
  have hb := allow_poly M
  have hy := y_poly M
  have hs := source_poly M
  unfold pivot guardY; fun_prop

theorem selected_poly : ComputableInPolyTime (selected M) encKnown encSpecs := by
  have ha := allow_poly M
  have ht := wireT_poly M
  have hx := x_poly M
  have hy := y_poly M
  have hl := unary_to_binary.comp (spanL_poly M)
  have hc := LC_poly M
  unfold selected filters; fun_prop

theorem veto_poly : ComputableInPolyTime (veto M) encKnown encSpec := by
  have hp := port_poly (DL_poly M) 3
  have hx := x_poly M
  unfold veto; fun_prop

theorem public_poly : ComputableInPolyTime (publicStep M) encKnown encStep :=
  check_poly ((selected_poly M).listAppend' (zeros_poly (copyR_poly M))) (veto_poly M)

theorem forward_poly_steps : ComputableInPolyTime (forwardWrites M) encKnown encSteps := by
  have hv := veto_poly M
  have hs := selected_poly M
  exact writes_poly (C := fun z => veto M z :: selected M z) (by fun_prop) (copyR_poly M)

theorem back_poly : ComputableInPolyTime (backSteps M) encKnown encSteps := by
  have hw := writes_poly (RC_poly M) (copyL_poly M)
  have hz := (RC_poly M).listAppend' (zeros_poly (copyL_poly M))
  unfold backSteps choose; fun_prop

theorem program_poly : ComputableInPolyTime (program M) encKnown encSteps := by
  have h1 := first_poly M
  have h2 := pivot_poly M
  have h3 := public_poly M
  have h4 := (forward_poly_steps M).listAppend' (undo_poly (back_poly M))
  unfold program rest; fun_prop

end SmithOdd.Undirected.Book
