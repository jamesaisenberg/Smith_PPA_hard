module
public import SmithOdd.ScriptValid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives


/-! The transition compiler uses a prefix length to locate each block.
Thus one range enumeration suffices to generate all event records. -/
@[expose] public section
namespace SmithOdd.Pairing.Script
open Block Schedule Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encStep := encProd encNat (encProd encSpecs (encProd encSpec encBool))
abbrev encSteps := encList encStep

variable {α : Type} {enc : α ↪ List Bool} {L : α → List Step} {t : α → Step}
    {C : α → List Spec} {j : α → ℕ}

theorem boundary_poly (ht : ComputableInPolyTime t enc encStep) :
    ComputableInPolyTime (fun x => boundary (t x)) enc encSpecs := by
  have hc := ht.snd'.snd'.fst'
  have hz := hc.snd'.snd'.snd'
  have hcond : ComputableInPolyTime (fun x => (op (t x)).1.1 && !(op (t x)).1.2)
      enc encBool := (ComputableInPolyTime.of_finite (fun k : Kind => k.1 && !k.2)
        (encIn := encKind) (encOut := encBool)).comp hc.fst'
  have he : ComputableInPolyTime (fun x =>
      [(test,(op (t x)).2.2.2,(op (t x)).2.2.2,(op (t x)).2.2.2)]) enc encSpecs := by
    unfold op; fun_prop
  refine ht.snd'.fst'.listAppend' (ite' ht.snd'.snd'.snd' ?_ (ite' hcond he (.const [])))
  unfold op; fun_prop

theorem chunk_poly (ht : ComputableInPolyTime t enc encStep) :
    ComputableInPolyTime (fun x => chunk (t x)) enc encSpecs := by
  refine ((boundary_poly ht).listAppend' ht.snd'.fst').listAppend' ?_
  unfold op; fun_prop

theorem payload_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => (L x).flatMap chunk) enc encSpecs :=
  flatMapWithInput hl (chunk_poly (.snd _ _))

theorem layout_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => layout (L x)) enc encSpecs :=
  (payload_poly hl).listAppend' (.const [stop])

theorem size_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => size (L x)) enc encUnary :=
  (length_list encSpec).comp (layout_poly hl)

theorem blocks_poly (hl : ComputableInPolyTime L enc encSteps) :
    Block.Poly enc (fun x => blocks (L x)) := slots_poly (layout_poly hl)

theorem targets_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => targets (L x)) enc encKeys :=
  (ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hl

theorem next_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => next (L x)) enc encSpecs := by
  have he (A : List Step) : next A =
      if A.length = 0 then [stop] else boundary (A.getD 0 blank) := by cases A <;> rfl
  simp_rw [he]
  exact ite_decide (((length_list encStep).comp hl).decide_eq' (.const 0)) (.const _)
    (boundary_poly (listGetDWithInput hl (.const 0) blank))

theorem index_poly (hj : ComputableInPolyTime j enc encNat)
    (hc : ComputableInPolyTime C enc encSpecs) :
    ComputableInPolyTime (fun x => index (j x) (C x)) enc encKeys := by
  simp only [index,List.range'_eq_map_range]
  exact mapWithInput (Tape.enumerate ((length_list encSpec).comp hc))
    ((hj.comp (.fst _ _)).binary_add' (.snd _ _))

theorem emit_poly (hj : ComputableInPolyTime j enc encNat)
    (ht : ComputableInPolyTime t enc encStep) (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => emit (j x) (t x) (L x)) enc encEvent := by
  have hp := boundary_poly ht
  have hm := hj.binary_add' (unary_to_binary.comp ((length_list encSpec).comp hp))
  have hg := ht.snd'.fst'
  have hv := hm.binary_add' (unary_to_binary.comp ((length_list encSpec).comp hg))
  have hr := hj.binary_add' (unary_to_binary.comp ((length_list encSpec).comp (chunk_poly ht)))
  exact (index_poly hj hp).prod ((index_poly hm hg).prod
    (hv.prod (ht.snd'.snd'.snd'.prod (index_poly hr (next_poly hl)))))

theorem events_poly (hl : ComputableInPolyTime L enc encSteps) :
    ComputableInPolyTime (fun x => events (L x)) enc encEvents := by
  have hi := ComputableInPolyTime.snd enc encUnary
  have he := hl.comp (ComputableInPolyTime.fst enc encUnary)
  have ho := unary_to_binary.comp ((length_list encSpec).comp
    (payload_poly (listTakeWithInput he hi)))
  exact mapWithInput (ComputableInPolyTime.range.comp ((length_list encStep).comp hl))
    (emit_poly ((ComputableInPolyTime.const 0).binary_add' ho)
      (listGetDWithInput he hi blank) (listDropWithInput he (hi.unary_add' (.const 1))))

theorem first_poly (hl : ComputableInPolyTime L enc encSteps) (hn : ∀ x, L x ≠ []) :
    ComputableInPolyTime (fun x => (plan (hn x)).first) enc encKeys :=
  index_poly (.const 0) (next_poly hl)

end SmithOdd.Pairing.Script
