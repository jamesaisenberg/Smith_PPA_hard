module
public import SmithOdd.ReadEmit
public import SmithOdd.MemoryPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Cost of directly emitting a chain under the hub encodings. -/
@[expose] public section
namespace SmithOdd.Hub.ReadChain
open Network Tape Pairing Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {src : β ↪ List Bool}
  {pin pos : α → ℕ → ℕ} {dirs : α → List Bool} {n : α → ℕ}
  (hp : Names enc pin) (hs : Names enc pos)
  (hn : ComputableInPolyTime n enc encNat)

include hp hs hn

theorem join_poly {x : β → α} {j : β → ℕ} (hx : ComputableInPolyTime x src enc)
    (hj : ComputableInPolyTime j src encNat) :
    ComputableInPolyTime (fun y => join (pin (x y)) (pos (x y)) (n (x y)) (j y)) src encNat :=
  ite_decide (hj.binary_lt' (hn.comp hx)) (lookup hs hx
    (((ComputableInPolyTime.const 58).binary_add'
      ((ComputableInPolyTime.const 24).binary_mul' hj)).binary_add' (.const 3)))
    (lookup hp hx (.const 1))

theorem base_poly : Names enc (fun x => baseName (pin x) (pos x) (n x)) := by
  have hx := ComputableInPolyTime.fst enc encNat
  have hi := ComputableInPolyTime.snd enc encNat
  exact ite_decide (hi.binary_lt' (.const 14))
    (ite_decide (hi.decide_eq' (.const 1)) (join_poly hp hs hn hx (.const 0)) hp)
    (lookup hs hx (hi.binary_sub' (.const 14)))

theorem cell_poly :
    Names (encProd enc encNat) (fun z : α × ℕ => cellName (pin z.1) (pos z.1) (n z.1) z.2) := by
  have hx := (ComputableInPolyTime.fst (encProd enc encNat) encNat).fst'
  have hj := (ComputableInPolyTime.fst (encProd enc encNat) encNat).snd'
  have hi := ComputableInPolyTime.snd (encProd enc encNat) encNat
  exact ite_decide (hi.binary_lt' (.const 24))
    (lookup hs hx (((ComputableInPolyTime.const 58).binary_add'
      ((ComputableInPolyTime.const 24).binary_mul' hj)).binary_add' hi))
    (ite_decide (hi.binary_lt' (.const 30))
      (lookup hp hx (((ComputableInPolyTime.const 14).binary_add'
        ((ComputableInPolyTime.const 6).binary_mul' hj)).binary_add' (hi.binary_sub' (.const 24))))
      (ite_decide (hi.decide_eq' (.const 30)) (join_poly hp hs hn hx (hj.binary_add' (.const 1)))
        (lookup hs hx (.const 0))))

omit hn in
theorem emit_poly (hd : ComputableInPolyTime dirs enc (encList encBool)) :
    ComputableInPolyTime (fun x => emit (pin x) (pos x) (dirs x).length (dirs x)) enc encEdgeList := by
  have hl := (length_list encBool).comp hd
  have hlen := unary_to_binary.comp hl
  have hc := (ComputableInPolyTime.of_finite ReadCell.wires (encIn := encBool)
    (encOut := encEdgeList)).comp (getBinary (hd.comp (.fst enc encNat)) (.snd enc encNat) false)
  exact (rename_poly (base_poly hp hs hlen) (.const ChordRing.base.legs)).listAppend'
    (flatMapWithInput (enumerate hl) (rename_poly (cell_poly hp hs hlen) hc))

end SmithOdd.Hub.ReadChain
