module

public import ShortIsolation
public import SmithOdd.LeafStepsPoly

@[expose] public section

/-! Uniformity of the gate data and the supplied full tape. Field generation
adapts SmithOdd.LeafStepsPoly, Aisenberg (Apache 2.0), to four incidences
and two selector-control gates. -/
namespace SmithOdd.Short.Tape
open Cslib.Complexity Undirected Pairing Pairing.Schedule Pairing.Block Pairing.Net
open Pairing.Record (field)
open Undirected.Book (port port_poly)
open Turing.MultiTapeTM ComputableInPolyTime

variable (M : Networks)

theorem field_poly : ComputableInPolyTime (fun z : Known => width z.val) encKnown encUnary :=
  width_poly Book.val_poly

theorem leftSize_poly : ComputableInPolyTime (fun z : Known => leftSize z.val) encKnown encUnary :=
  ((ComputableInPolyTime.const 1).unary_add' field_poly).unary_add' field_poly

theorem rightSize_poly : ComputableInPolyTime (fun z : Known => rightSize z.val) encKnown encUnary :=
  (((ComputableInPolyTime.const 3).unary_add' field_poly).unary_add' field_poly).unary_add' field_poly

theorem stop_poly : ComputableInPolyTime (stop M) encKnown encUnary :=
  ((ComputableInPolyTime.const 0).unary_add' leftSize_poly).unary_add' M.left.costK

theorem T_poly : ComputableInPolyTime (T M) encKnown encUnary :=
  (stop_poly M).unary_add' (.const 2)

theorem spanR_poly : ComputableInPolyTime (spanR M) encKnown encUnary :=
  rightSize_poly.unary_add' M.right.costK

theorem wireA_poly : ComputableInPolyTime (A M) encKnown encNat :=
  unary_to_binary.comp ((stop_poly M).unary_add' (.const 1))

theorem wireT_poly : ComputableInPolyTime (T M) encKnown encNat :=
  unary_to_binary.comp ((stop_poly M).unary_add' (.const 2))

theorem x_poly : ComputableInPolyTime (x M) encKnown encNat :=
  unary_to_binary.comp ((T_poly M).unary_add' (.const 1))

theorem y_poly : ComputableInPolyTime (y M) encKnown encNat :=
  unary_to_binary.comp ((T_poly M).unary_add' (.const 2))

theorem DL_poly : ComputableInPolyTime (DL M) encKnown encData :=
  M.left.costD.comp (id'.prod (.const 0))

theorem DR_poly : ComputableInPolyTime (DR M) encKnown encData :=
  M.right.costD.comp (id'.prod (unary_to_binary.comp (T_poly M)))

theorem LG_poly : ComputableInPolyTime (LG M) encKnown encGates := by
  have hd := DL_poly M
  have ha := wireA_poly M
  have ht := wireT_poly M
  have h1 := port_poly hd 1
  have h2 := port_poly hd 2
  unfold LG stamp
  fun_prop

theorem RG_poly : ComputableInPolyTime (RG M) encKnown encGates := (DR_poly M).fst'

theorem range_poly {s t : Known → ℕ} {L : Known → List Lit}
    (hs : ComputableInPolyTime s encKnown encNat)
    (ht : ComputableInPolyTime t encKnown encNat) (h : Bool)
    (hL : ComputableInPolyTime L encKnown encLits) :
    ComputableInPolyTime (fun z => field (s z) (width z.val) (t z) h (L z)) encKnown encGates := by
  have ha := ComputableInPolyTime.fst encKnown encUnary
  have hi := ComputableInPolyTime.snd encKnown encUnary
  have hx := ((hs.comp ha).binary_add' (.const 1)).binary_add' (unary_to_binary.comp hi)
  exact mapWithInput (ComputableInPolyTime.range.comp field_poly)
    (hx.prod (((ht.comp ha).prod (.const (!h))).prod
      (listGetDWithInput (hL.comp ha) hi Script.cold)))

theorem G_poly : ComputableInPolyTime (G M) encKnown encGates := by
  have hd := listDropWithInput (DR_poly M).snd' (.const 1)
  have hn := unary_to_binary.comp field_poly
  have h1 : ComputableInPolyTime (fun _ => 1) encKnown encNat := .const 1
  exact ((range_poly h1 h1 false (listTakeWithInput hd field_poly)).listAppend'
    (range_poly (h1.binary_add' hn) h1 true (listDropWithInput hd field_poly))).listAppend'
      (LG_poly M)

theorem F_poly : ComputableInPolyTime (F M) encKnown encGates := by
  have hd := listDropWithInput (DL_poly M).snd' (.const 4)
  have he := listDropWithInput hd field_poly
  have hn := unary_to_binary.comp field_poly
  have ho := unary_to_binary.comp ((T_poly M).unary_add' (.const 3))
  have h1 : ComputableInPolyTime (fun z => [thirdGate M z]) encKnown encGates := by
    have hx := x_poly M
    have hy := y_poly M
    unfold thirdGate; fun_prop
  exact (((h1.listAppend' (range_poly ho ho true (listTakeWithInput hd field_poly))).listAppend'
    (range_poly (ho.binary_add' hn) (x_poly M) true (listTakeWithInput he field_poly))).listAppend'
    (range_poly ((ho.binary_add' hn).binary_add' hn) (y_poly M) true
      (listDropWithInput he field_poly))).listAppend' (RG_poly M)

theorem tailR_poly : ComputableInPolyTime (tailR M) encKnown encUnary :=
  ((((ComputableInPolyTime.const 1).unary_add' field_poly).unary_add' field_poly).unary_add'
    field_poly).unary_add' M.right.costK

theorem size_poly : ComputableInPolyTime (size M) encKnown encUnary :=
  (T_poly M).unary_add' (spanR_poly M)

theorem key_poly : ComputableInPolyTime knownKey encKnown encBits := by
  have hz := computableInPolyTime_zeroVertex_comp Book.val_poly.fst'
  exact formL_poly Book.val_poly ((ComputableInPolyTime.const false).prod (hz.prod hz))

theorem public_poly :
    ComputableInPolyTime (fun z : Known × Name => publicTape M z.1 z.2)
      (encProd encKnown encBits) encBits := by
  have ha := Book.val_poly.comp (.fst encKnown encBits)
  have hs := ComputableInPolyTime.snd encKnown encBits
  have hl := getL_poly ha hs
  have hu := tag_poly ha (first_poly ha hl)
  have hw := opt2_poly ha hl
  have hc := bool_or.comp (hu.fst'.prod hw.fst')
  have ht := bool_or.comp (hu.snd'.prod hw.snd')
  have hz := computableInPolyTime_zeroVertex_comp
    (((ComputableInPolyTime.const 1).unary_add' (tailR_poly M)).comp (.fst encKnown encBits))
  exact bitsAppend (bitsAppend (bitsAppend hs M.left.costE) (bitsCons hc (bitsCons ht (.const []))))
    (bitsCons (.const true) hz)

theorem supplied_poly :
    ComputableInPolyTime (fun z : Known => publicTape M z (knownKey z)) encKnown encBits :=
  (public_poly M).comp (id'.prod key_poly)

theorem read_poly : ComputableInPolyTime
    (fun p : Known × Name => p.2.take (leftSize p.1.val)) (encProd encKnown encBits) encBits :=
  bitsTakeWithInput (.snd _ _) (leftSize_poly.comp (.fst encKnown encBits))

end SmithOdd.Short.Tape
