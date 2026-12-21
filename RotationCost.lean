module

public import PathLeaf
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-! Uniform cost of computing the path graph and both neighbors.
Pivot indices are unary and vertex labels are binary. -/
namespace SmithOdd.Rotate
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encPort := encProd Double.encTour encUnary
abbrev encPivots := encList encUnary
abbrev encInput := encProd encSMITH encBits

theorem size_cost : ComputableInPolyTime m encSMITH encUnary :=
  (length_list encNat).comp vertices_poly
theorem width_cost : ComputableInPolyTime width encSMITH encUnary := by
  unfold width
  simp only [pow_two]
  exact ((size_cost.unary_mul' size_cost).unary_add' size_cost).unary_add' (.const 1)

theorem zero_cost : ComputableInPolyTime (fun x => zeroVertex (width x)) encSMITH encBits :=
  listToBits.comp (replicate width_cost (.const false))

section
variable {α : Type} {e : α ↪ List Bool} {X : α → Instance} {p : α → List ℕ}
    {a : α → Port} {l : α → List ℕ} {i : α → ℕ}

theorem pivots_cost (hx : ComputableInPolyTime X e encSMITH)
    (hp : ComputableInPolyTime p e Double.encTour) :
    ComputableInPolyTime (fun z => pivots (X z) (p z)) e encPivots := by
  have hl := (length_list encNat).comp hp
  have h1 := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hg := raw_poly.fst'.comp (hx.comp h1)
  have hlast := (listGetDWithInput hp (hl.unary_sub' (.const 1)) 0).comp h1
  have ha := Graph.computableInPolyTime_adjBool.comp
    ((hg.prod hlast).prod (listGetDWithInput (hp.comp h1) hi 0))
  exact filterWithInput (ComputableInPolyTime.range.comp hl)
    (bool_and' (bool_and' (unary_le' (.const 1) hi)
    ((hi.unary_add' (.const 2)).unary_lt' (hl.comp h1))) ha)

theorem center_cost (hl : ComputableInPolyTime l e encPivots) :
    ComputableInPolyTime (fun z => center (l z)) e encUnary :=
  listGetDWithInput hl (((length_list encUnary).comp hl).unary_div' (.const 2)) 0

theorem mate_cost (hl : ComputableInPolyTime l e encPivots)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => mate (l z) (i z)) e encUnary :=
  listGetDWithInput hl ((((length_list encUnary).comp hl).unary_sub' (.const 1)).unary_sub'
    (idxOfWithInput hl hi)) 0

theorem origin_cost : ComputableInPolyTime origin encSMITH encPort :=
  raw_poly.snd'.prod (center_cost (pivots_cost .id' raw_poly.snd'))

theorem test_cost (hx : ComputableInPolyTime X e encSMITH)
    (ha : ComputableInPolyTime a e encPort) :
    ComputableInPolyTime (fun z => test (X z) (a z)) e encBool := by
  have hp := ha.fst'
  have he := Graph.computableInPolyTime_enumeratesBool.comp ((vertices_poly.comp hx).prod hp)
  have hn := unary_le' (.const 3) ((length_list encNat).comp hp)
  have hf := (listTakeWithInput hp (.const 2)).decide_eq'
    (listTakeWithInput (raw_poly.snd'.comp hx) (.const 2))
  have hj := ComputableInPolyTime.fst (encProd e encNat) encNat
  have hi := ComputableInPolyTime.fst e encNat
  have hg := (raw_poly.fst'.comp hx).comp (hi.comp hj)
  have hchain := Graph.computableInPolyTime_chainBool (r:=fun z => (G (X z)).adjBool)
    (Graph.computableInPolyTime_adjBool.comp ((hg.prod
      ((ComputableInPolyTime.snd e encNat).comp hj)).prod (.snd _ _))) hp
  exact bool_and' (bool_and' (bool_and' (bool_and' he hn) hf) hchain)
    (decide_mem (pivots_cost hx hp) ha.snd')

theorem name_cost (hx : ComputableInPolyTime X e encSMITH)
    (ha : ComputableInPolyTime a e encPort) :
    ComputableInPolyTime (fun z => name (X z) (a z)) e encBits := by
  have hi := computableInPolyTime_padBits (size_cost.comp hx)
    (listToBits.comp (replicate ha.snd' (.const true)))
  exact ite_decide (ha.decide_eq' (origin_cost.comp hx)) (zero_cost.comp hx)
    (bitsCons (.const true) (bitsAppend (certificate_poly.comp (hx.prod ha.fst')) hi))
end

theorem read_cost : ComputableInPolyTime (fun z : Instance × List Bool => read z.1 z.2)
    encInput encPort := by
  have hx := ComputableInPolyTime.fst encSMITH encBits
  have hw := ComputableInPolyTime.snd encSMITH encBits
  have hn := size_cost.comp hx
  have ht := bitsTail.comp hw
  have hs : ComputableInPolyTime (fun z : Instance × List Bool => m z.1 ^ 2) encInput encUnary := by
    simp only [pow_two]
    exact hn.unary_mul' hn
  have hp := Graph.computableInPolyTime_decodeVertexList.comp
    ((vertices_poly.comp hx).prod (bitsTakeWithInput ht hs))
  have hi := idxOfWithInput (bitsToList.comp (bitsDropWithInput ht hs)) (.const false)
  exact ite_decide (hw.decide_eq' (zero_cost.comp hx)) (origin_cost.comp hx) (hp.prod hi)

theorem step_cost {f : Instance → Port → Port}
    (hf : ComputableInPolyTime (fun z : Instance × Port => f z.1 z.2)
      (encProd encSMITH encPort) encPort) : ComputableInPolyTime (step f) encInput encBits := by
  have hx := ComputableInPolyTime.fst encSMITH encBits
  have hw := ComputableInPolyTime.snd encSMITH encBits
  exact ite' (bool_and' (test_cost hx read_cost) ((name_cost hx read_cost).decide_eq' hw))
    (name_cost hx (hf.comp (hx.prod read_cost))) hw

theorem A_cost : ComputableInPolyTime A encInput encBits := by
  apply step_cost (f:=fun _ => flip)
  have ha := ComputableInPolyTime.snd encSMITH encPort
  have hi := ha.snd'.unary_add' (.const 1)
  exact ((listTakeWithInput ha.fst' hi).listAppend'
    ((listReverse encNat).comp (listDropWithInput ha.fst' hi))).prod ha.snd'

theorem B_cost : ComputableInPolyTime B encInput encBits := by
  apply step_cost (f:=pair)
  have ha := ComputableInPolyTime.snd encSMITH encPort
  exact ha.fst'.prod (mate_cost (pivots_cost (.fst _ _) ha.fst') ha.snd')

end SmithOdd.Rotate
