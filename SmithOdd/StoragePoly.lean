module
public import SmithOdd.Storage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives


/-! Polynomial-time construction of storage words. -/
@[expose] public section
namespace SmithOdd.Pairing.Store
open Network Tape Hub Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encMode := encProd encBool encBool

variable {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {m : α → ℕ → Mode}

def ModePoly (enc : α ↪ List Bool) (m : α → ℕ → Mode) :=
  ComputableInPolyTime (fun z : α × ℕ => m z.1 z.2) (encProd enc encNat) encMode

theorem shift_poly {i : α → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    Names enc (fun x => shift (i x)) := by
  have hj := ComputableInPolyTime.snd enc encNat
  exact ite_decide (hj.binary_lt' (.const 2)) hj
    (((ComputableInPolyTime.const 6).binary_mul' (hi.comp (.fst _ _))).binary_add' hj)

theorem program_poly (hn : ComputableInPolyTime n enc encUnary) (hm : ModePoly enc m) :
    ComputableInPolyTime (fun x => program (n x) (m x)) enc encEdgeList := by
  have hc := (ComputableInPolyTime.of_finite code (encIn := encMode) (encOut := encEdgeList)).comp hm
  apply flatMapWithInput (enumerate hn)
  exact rename_poly (shift_poly (.snd enc encNat)) hc

theorem init_poly (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => init (n x)) enc encEdgeList := by
  have hs : ComputableInPolyTime (fun x => entries (List.range (n x)) false) enc encEdgeList :=
    flatMapWithInput (enumerate hn)
      (rename_poly (shift_poly (.snd enc encNat)) (.const (signal 2 false)))
  change ComputableInPolyTime (fun x => (0,1)::entries (List.range (n x)) false) enc encEdgeList
  fun_prop

theorem word_poly (hn : ComputableInPolyTime n enc encUnary) (hm : ModePoly enc m)
    (hp : ∀ x, 0 < n x) : Word.Poly enc (fun x => word (hp x) (m x)) :=
  Closing.poly (fun x => closing (hp x) (m x)) (init_poly hn) (program_poly hn hm)

end SmithOdd.Pairing.Store
