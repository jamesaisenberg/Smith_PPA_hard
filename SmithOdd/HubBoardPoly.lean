module
public import SmithOdd.HubReport
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Constructing the board and decoding its phase report are polynomial
time given uniform access to the ring sizes, label map and wire pairing. -/
@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Double

abbrev encPair := encProd encNat encNat

structure Sized {α : Type} (enc : α ↪ List Bool) (B : α → Board) : Prop where
  children : ComputableInPolyTime (fun x => (B x).children) enc encTour
  size : ComputableInPolyTime (fun z : α × ℕ => (B z.1).size z.2) (encProd enc encNat) encUnary
  loc : ComputableInPolyTime (fun z : α × (ℕ × ℕ) => (B z.1).loc z.2.1 z.2.2)
    (encProd enc encPair) encNat

namespace Sized

variable {α β : Type} {enc : α ↪ List Bool} {out : β ↪ List Bool} {B : α → Board}
    (h : Sized enc B)

include h

theorem rings : ComputableInPolyTime (fun x => (B x).rings) enc encTour := by
  have hc := h.children
  unfold Board.rings
  fun_prop

theorem sizeNat : ComputableInPolyTime (fun z : α × ℕ => (B z.1).size z.2)
    (encProd enc encNat) encNat := unary_to_binary.comp h.size

theorem positions : ComputableInPolyTime (fun x => (B x).positions) enc encEdgeList := by
  unfold Board.positions
  apply flatMapWithInput h.rings
  have hr : ComputableInPolyTime List.range encUnary encTour :=
    by simpa [Function.comp_def] using (ComputableInPolyTime.map unary_to_binary).comp ComputableInPolyTime.range
  apply mapWithInput (hr.comp h.size)
  exact ((ComputableInPolyTime.snd enc encNat).comp (.fst _ _)).prod (.snd _ _)

theorem pos {x : β → α} {i k : β → ℕ}
    (hx : ComputableInPolyTime x out enc) (hi : ComputableInPolyTime i out encNat)
    (hk : ComputableInPolyTime k out encNat) :
    ComputableInPolyTime (fun z => (B (x z)).pos (i z) (k z)) out encNat := by
  have hl := h.loc.comp (hx.prod (hi.prod hk))
  unfold Board.pos
  exact binary_mul' (.const 2) (hl.binary_add' (.const 1))

theorem point : ComputableInPolyTime (fun z : α × (ℕ × ℕ) => (B z.1).point z.2)
    (encProd enc encPair) encNat :=
  h.pos (.fst _ _) (ComputableInPolyTime.snd _ _).fst' (ComputableInPolyTime.snd _ _).snd'

theorem next {x : β → α} {i k : β → ℕ}
    (hx : ComputableInPolyTime x out enc) (hi : ComputableInPolyTime i out encNat)
    (hk : ComputableInPolyTime k out encNat) :
    ComputableInPolyTime (fun z => (B (x z)).next (i z) (k z)) out encNat := by
  have hs := h.sizeNat.comp (hx.prod hi)
  unfold Board.next
  exact ite_decide ((hk.binary_add' (.const 1)).decide_eq' hs) (.const 0) (hk.binary_add' (.const 1))

theorem edge : ComputableInPolyTime (fun z : α × (ℕ × ℕ) => (B z.1).edge z.2)
    (encProd enc encPair) encPair := by
  have hx := ComputableInPolyTime.fst enc encPair
  have hi := (ComputableInPolyTime.snd enc encPair).fst'
  have hk := (ComputableInPolyTime.snd enc encPair).snd'
  exact h.point.prod (h.pos hx hi (h.next hx hi hk))

theorem link : ComputableInPolyTime (fun z : α × ℕ => (B z.1).link z.2)
    (encProd enc encNat) encPair := by
  have hx := ComputableInPolyTime.fst enc encNat
  have hi := ComputableInPolyTime.snd enc encNat
  exact (ite_decide (hi.decide_eq' (.const 0)) (.const 0) (h.pos hx (.const 0) hi)).prod
    (h.pos hx hi (.const 0))

theorem core : ComputableInPolyTime (fun x => (B x).core) enc encGraph := by
  have hv := mapWithInput (f := fun x => (B x).point) h.positions h.point
  have he := mapWithInput (f := fun x => (B x).edge) h.positions h.edge
  have hl := mapWithInput (f := fun x => (B x).link) h.rings h.link
  unfold Board.core
  fun_prop

theorem free : ComputableInPolyTime (fun x => (B x).free) enc encTour := by
  have ht : ComputableInPolyTime (fun z : α × (ℕ × ℕ) =>
      decide (z.2.2 ≠ 0) && !(decide (z.2.1 = 0) && (B z.1).children.contains z.2.2))
      (encProd enc encPair) encBool := by
    have hc := h.children.comp (ComputableInPolyTime.fst enc encPair)
    fun_prop
  have hm := mapWithInput (f := fun x => (B x).point) (filterWithInput
    (test := fun x z => decide (z.2 ≠ 0) && !(decide (z.1 = 0) && (B x).children.contains z.2))
    h.positions ht) h.point
  unfold Board.free
  fun_prop

theorem decode : ComputableInPolyTime (fun z : α × Code => (B z.1).decode z.2)
    (encProd enc encCode) encReport := by
  have hx := ComputableInPolyTime.fst enc encCode
  have hp := h.positions.comp hx
  have hr := h.rings.comp hx
  apply ComputableInPolyTime.prod
  · refine listGetDWithInput (filterWithInput hp ?_) (.const 0) (0,0)
    have hf := ComputableInPolyTime.fst (encProd enc encCode) encPair
    have he := h.point.comp (hf.fst'.prod (.snd _ _))
    exact (he.binary_add' (.const 3)).decide_eq' hf.snd'.fst'
  · apply mapWithInput hr
    have hf := ComputableInPolyTime.fst (encProd enc encCode) encNat
    have hi := ComputableInPolyTime.snd (encProd enc encCode) encNat
    have hg : ComputableInPolyTime (fun z : (α × Code) × ℕ => Graph.mk [] z.1.2.2)
        (encProd (encProd enc encCode) encNat) encGraph :=
      ((ComputableInPolyTime.const (encOut := encTour) []).prod hf.snd'.snd').of_enc_eq fun _ => rfl
    exact Graph.computableInPolyTime_adjBool_comp hg (h.pos hf.fst' hi (.const 0))
      (h.pos hf.fst' hi (h.next hf.fst' hi (.const 0)))

end Sized

end SmithOdd.Hub
