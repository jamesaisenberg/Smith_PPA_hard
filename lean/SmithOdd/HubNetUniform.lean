module
public import SmithOdd.HubNetCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Uniform realization by signed AND equations, including polynomial
time for constructing an assignment to all internal variables. -/
@[expose] public section
namespace SmithOdd.Pairing.Net
open Block Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

namespace Code

abbrev encRaw := Boolean.encGate
abbrev encRawList := encList encRaw

variable {o n i j : α → ℕ} {G : α → RawList} {g : α → Raw} {C : α → CircuitCode}
    {x y : α → Lit} {op : α → Boolean.Op} {u : α → List Bool}

theorem sign_poly (ho : ComputableInPolyTime op enc Boolean.encOp) :
    ComputableInPolyTime (fun z => sign (op z)) enc encBool :=
  (ComputableInPolyTime.of_finite sign (encIn := Boolean.encOp) (encOut := encBool)).comp ho

theorem signAt_poly (hn : ComputableInPolyTime n enc encNat)
    (hg : ComputableInPolyTime G enc encRawList) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun z => signAt (n z) (G z) (j z)) enc encBool :=
  ite_decide (hj.binary_lt' hn) (.const false)
    (sign_poly (Hub.getBinary hg (hj.binary_sub' hn) empty).fst')

theorem wire_poly (ho : ComputableInPolyTime o enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hg : ComputableInPolyTime G enc encRawList)
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun z => wire (o z) (n z) (G z) (j z)) enc encLit :=
  ite_decide (hj.binary_lt' (hn.binary_add' (unary_to_binary.comp ((length_list encRaw).comp hg))))
    (((ho.binary_add' (.const 1)).binary_add' hj).prod (signAt_poly hn hg hj))
    (.const (0,false))

theorem arg_poly (ho : ComputableInPolyTime o enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hg : ComputableInPolyTime G enc encRawList)
    (h : ComputableInPolyTime g enc encRaw) (i : ℕ) :
    ComputableInPolyTime (fun z => arg (o z) (n z) (G z) (g z) i) enc encLit :=
  wire_poly ho hn hg (listGetD_dyn h.snd' (.const i)
    (hn.binary_add' (unary_to_binary.comp ((length_list encRaw).comp hg))))

theorem neg_poly (hx : ComputableInPolyTime x enc encLit) :
    ComputableInPolyTime (fun z => neg (x z)) enc encLit :=
  hx.fst'.prod ((ComputableInPolyTime.of_finite Bool.not (encIn := encBool)
    (encOut := encBool)).comp hx.snd')

theorem pair_poly (hop : ComputableInPolyTime op enc Boolean.encOp)
    (hx : ComputableInPolyTime x enc encLit) (hy : ComputableInPolyTime y enc encLit) :
    ComputableInPolyTime (fun z => pair (op z) (x z) (y z)) enc (encProd encLit encLit) := by
  have he (a : Boolean.Op) (x y : Lit) :
      pair a x y = if a = .and then (x,y) else if a = .or then (neg x,neg y)
        else if a = .not then (neg x,(0,true)) else ((0,decide (a = .const true)),(0,true)) := by
    cases a with
    | const b => cases b <;> rfl
    | _ => rfl
  simp_rw [he]
  exact ite_decide (hop.decide_eq' (.const Boolean.Op.and)) (hx.prod hy)
    (ite_decide (hop.decide_eq' (.const Boolean.Op.or)) ((neg_poly hx).prod (neg_poly hy))
      (ite_decide (hop.decide_eq' (.const Boolean.Op.not)) ((neg_poly hx).prod (.const _))
        (((ComputableInPolyTime.const 0).prod (hop.decide_eq' (.const (Boolean.Op.const true)))).prod (.const _))))

theorem one_poly (ho : ComputableInPolyTime o enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hg : ComputableInPolyTime G enc encRawList)
    (h : ComputableInPolyTime g enc encRaw) :
    ComputableInPolyTime (fun z => one (o z) (n z) (G z) (g z)) enc encGate :=
  (((ho.binary_add' hn).binary_add' (.const 1)).binary_add'
    (unary_to_binary.comp ((length_list encRaw).comp hg))).prod
      (pair_poly h.fst' (arg_poly ho hn hg h 0) (arg_poly ho hn hg h 1))

theorem gates_poly (ho : ComputableInPolyTime o enc encNat)
    (hn : ComputableInPolyTime n enc encNat) (hg : ComputableInPolyTime G enc encRawList) :
    ComputableInPolyTime (fun z => gates (o z) (n z) (G z)) enc encGates := by
  have hx := ComputableInPolyTime.fst enc encUnary
  have hi := ComputableInPolyTime.snd enc encUnary
  have hh := hg.comp hx
  exact mapWithInput (ComputableInPolyTime.range.comp ((length_list encRaw).comp hg))
    (one_poly (ho.comp hx) (hn.comp hx) (listTakeWithInput hh hi)
      (listGetDWithInput hh hi empty))

theorem compile_poly (hn : ComputableInPolyTime n enc encNat)
    (hc : ComputableInPolyTime C enc Boolean.encCode) (ho : ComputableInPolyTime o enc encNat) :
    ComputableInPolyTime (fun z => compile (n z) (C z) (o z)) enc encData := by
  have hx := ComputableInPolyTime.fst enc encNat
  exact (gates_poly ho hn hc.fst').prod (mapWithInput hc.snd'
    (wire_poly (ho.comp hx) (hn.comp hx) (hc.fst'.comp hx) (.snd _ _)))

theorem extend_poly (hn : ComputableInPolyTime n enc encNat)
    (hg : ComputableInPolyTime G enc encRawList) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun z => extend (n z) (G z) (u z)) enc encBits := by
  have hx := ComputableInPolyTime.fst enc encUnary
  have hi := ComputableInPolyTime.snd enc encUnary
  have hr := bitsToList.comp (Boolean.computableInPolyTime_evalCode hu hg)
  have hv := Hub.getBinary (hr.comp hx) ((hn.comp hx).binary_add' (unary_to_binary.comp hi)) false
  have hs := sign_poly (listGetDWithInput (hg.comp hx) hi empty).fst'
  exact listToBits.comp (mapWithInput (ComputableInPolyTime.range.comp
    ((length_list encRaw).comp hg)) ((ComputableInPolyTime.of_finite
      (fun p : Bool × Bool => p.1 ^^ p.2) (encIn := encProd encBool encBool)
      (encOut := encBool)).comp (hv.prod hs)))

end Code

theorem uniform {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits)
    (hlen : ∀ a u, u.length = n a → (F (a, u)).length = m a) :
    Nonempty (Uniform enc n F) := by
  obtain ⟨C,hc,hs⟩ := exists_uniformCircuitCodes hn hm hF hlen
  have hb := unary_to_binary.comp hn
  refine ⟨⟨fun a => (C a).1.length,fun a => Code.compile (n a) (C a),
    fun a => Code.extend (n a) (C a).1,(length_list Code.encRaw).comp hc.fst',
    Code.compile_poly (hb.comp (.fst _ _)) (hc.comp (.fst _ _)) (.snd _ _),
    Code.extend_poly (hb.comp (.fst _ _)) (hc.fst'.comp (.fst _ _)) (.snd _ _),?_⟩⟩
  intro a
  have h := Code.realizes (n a) (C a)
  exact ⟨h.length,h.targets,h.ordered,h.bounded,h.exact,fun o v hz hv =>
    (h.output o v hz hv).trans (hs a _ (length_bits _ _ _))⟩

end SmithOdd.Pairing.Net
