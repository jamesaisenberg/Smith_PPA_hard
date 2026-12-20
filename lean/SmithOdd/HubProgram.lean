module
public import SmithOdd.HubBoardPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-! A search reduction from changing an accepted ring report. -/
@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Double

namespace Move

variable {α : Type} {enc : α ↪ List Bool}

theorem atRing_poly {d : α → Move} {i : α → ℕ}
    (hr : ComputableInPolyTime (fun x => (d x).ring) enc encNat)
    (hs : ComputableInPolyTime (fun x => (d x).slot) enc encNat)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => (d x).atRing (i x)) enc encNat :=
  ite_decide (hi.decide_eq' hr) hs (ite_decide (hi.decide_eq' (.const 0)) hr (.const 0))

theorem alt_poly {b : α → Bool} {k : α → ℕ}
    (hb : ComputableInPolyTime b enc encBool) (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => Ring.alt (b x) (k x)) enc encBool :=
  ite_decide ((hk.binary_mod' (.const 2)).decide_eq' (.const 0)) hb
    ((ComputableInPolyTime.of_finite (fun b : Bool => !b)
      (encIn := encBool) (encOut := encBool)).comp hb)

theorem bits_poly {j k : α → ℕ} {b : α → Bool}
    (hj : ComputableInPolyTime j enc encNat) (hb : ComputableInPolyTime b enc encBool)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => bits (j x) (b x) (k x)) enc encBool :=
  ite_decide (hj.decide_eq' (.const 0)) (alt_poly hb hk)
    (ite_decide (hk.binary_lt' hj) (alt_poly (.const false) hk)
      (alt_poly (.const false) (hk.binary_sub' hj)))

end Move

namespace Program

variable {α : Type} {enc : α ↪ List Bool} {C : Program α}

/-- The only unary output required is the number of slots on a ring.
The compiler can return zero for undeclared rings. -/
structure Poly (enc : α ↪ List Bool) (C : Program α) : Prop where
  board : Sized enc (fun x => (C.board x).B)
  mate : ComputableInPolyTime (fun z : α × ℕ => (C.board z.1).mate z.2)
    (encProd enc encNat) encNat
  start : ComputableInPolyTime (fun x => ((C.start x).ring,(C.start x).slot)) enc encPair
  bits : ComputableInPolyTime (fun z : α × ℕ => C.bits z.1 z.2) (encProd enc encNat) encBool

namespace Poly

variable (h : Poly enc C)
include h

theorem wires : Efficient enc C.family.wires := by
  refine ⟨h.board.core,.const 1,.const 0,?_,?_,?_⟩
  · have hp : ComputableInPolyTime Paired.port encNat encNat :=
      binary_add' .id' (.const 3)
    exact (ComputableInPolyTime.map hp).comp h.board.free
  · have hbase := (ComputableInPolyTime.snd enc encNat).binary_sub' (.const 3)
    exact (h.mate.comp ((ComputableInPolyTime.fst enc encNat).prod hbase)).binary_add' (.const 3)
  · exact (ComputableInPolyTime.snd enc encNat).binary_sub' (.const 3)

theorem atRing : ComputableInPolyTime (fun z : α × ℕ => (C.start z.1).atRing z.2)
    (encProd enc encNat) encNat :=
  Move.atRing_poly (d := fun z : α × ℕ => C.start z.1) (h.start.fst'.comp (.fst _ _))
    (h.start.snd'.comp (.fst _ _)) (.snd _ _)

theorem bit : ComputableInPolyTime
    (fun z : α × (ℕ × ℕ) => ((C.start z.1).marks (C.bits z.1)).bit z.2.1 z.2.2)
    (encProd enc encPair) encBool := by
  have hx := ComputableInPolyTime.fst enc encPair
  have hix := ComputableInPolyTime.snd enc encPair
  exact Move.bits_poly (h.atRing.comp (hx.prod hix.fst')) (h.bits.comp (hx.prod hix.fst'))
    hix.snd'

theorem link : ComputableInPolyTime
    (fun z : α × ℕ => ((C.start z.1).marks (C.bits z.1)).link z.2)
    (encProd enc encNat) encBool := by
  have ht := h.atRing
  change ComputableInPolyTime (fun z : α × ℕ => decide ((C.start z.1).atRing z.2 ≠ 0)) _ _
  fun_prop

theorem label : ComputableInPolyTime (fun x => (C.start x).label (C.board x).B)
    enc encNat :=
  ite_decide (h.start.snd'.decide_eq' (.const 0)) (.const 0)
    (h.board.pos .id' h.start.fst' h.start.snd')

theorem initial : ComputableInPolyTime C.family.initial enc encCode := by
  have he := filterWithInput
    (test := fun x z => ((C.start x).marks (C.bits x)).bit z.1 z.2) h.board.positions h.bit
  have hl := filterWithInput
    (test := fun x => ((C.start x).marks (C.bits x)).link) h.board.rings h.link
  have h1 := mapWithInput (f := fun x => (C.board x).B.edge) he h.board.edge
  have h2 := mapWithInput (f := fun x => (C.board x).B.link) hl h.board.link
  exact (h.label.binary_add' (.const 3)).prod (h1.listAppend' h2)

theorem family : C.family.Poly enc := ⟨h.wires,h.initial⟩

end Poly

def Search (C : Program α) (x : α) (w : List Bool) :=
  ∃ r, C.Answer x r ∧ w = encReport r

theorem to_states (h : C.Poly enc) :
    SearchReducible enc enc C.Search C.family.Change := by
  let D : Decoder encCode := Decoder.pair Decoder.nat (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
  refine ⟨id,fun z => encReport ((C.board z.1).B.decode (D.decode z.2)),.id',?_,?_,?_⟩
  · exact (h.board.decode.comp ((ComputableInPolyTime.fst enc encBits).prod
      (D.computableInPolyTime.comp (ComputableInPolyTime.snd enc encBits)))).of_enc_eq fun _ => rfl
  · intro x hx
    obtain ⟨_,_,hw,_⟩ := mem_searchDomain.mp hx
    exact (C.family.new_iff x).mp (C.complete hw)
  · rintro x _ ⟨d,hd,rfl⟩
    change C.Search x (encReport ((C.board x).B.decode (D.decode (encCode d))))
    rw [D.decode_enc]
    exact ⟨_,C.sound hd,rfl⟩

theorem reduction (h : C.Poly enc) :
    SearchReducible enc encSMITH C.Search SMITH_odd :=
  (to_states h).trans (C.family.reduction h.family)

end Program
end SmithOdd.Hub
