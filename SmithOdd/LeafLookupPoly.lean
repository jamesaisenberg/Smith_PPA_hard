module
public import SmithOdd.LeafBookPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Uniform time for the input checks, controls and selected names. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {a : α → Input} {u v s : α → Name}

private theorem band {x y : α → Bool} (hx : ComputableInPolyTime x enc encBool)
    (hy : ComputableInPolyTime y enc encBool) :
    ComputableInPolyTime (fun i => x i && y i) enc encBool := bool_and.comp (hx.prod hy)

private theorem bor {x y : α → Bool} (hx : ComputableInPolyTime x enc encBool)
    (hy : ComputableInPolyTime y enc encBool) :
    ComputableInPolyTime (fun i => x i || y i) enc encBool := bool_or.comp (hx.prod hy)

variable (ha : ComputableInPolyTime a enc encLeaf) (hs : ComputableInPolyTime s enc encBits)
include ha

theorem edge_poly (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun i => edge (a i) (u i) (v i)) enc encBool :=
  band (adj_poly ha hu hv) (bitsWordLt hu hv)

theorem alive_poly (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => alive (a i) (u i)) enc encBool :=
  bor (adj_poly ha hu (fst_poly.comp (ha.prod hu))) (adj_poly ha hu (snd_poly.comp (ha.prod hu)))

theorem neighbor_poly (hu : ComputableInPolyTime u enc encBits) (x : Bool) :
    ComputableInPolyTime (fun i => neighbor (a i) (u i) x) enc encBits :=
  ite' (band (adj_poly ha hu (fst_poly.comp (ha.prod hu))) (.const (!x)))
    (fst_poly.comp (ha.prod hu)) (snd_poly.comp (ha.prod hu))

include hs

theorem checkL_poly : ComputableInPolyTime (fun i => checkL (a i) (s i)) enc encBool := by
  have hu := lo_poly ha (activeL_poly ha hs)
  have hv := hi_poly ha (activeL_poly ha hs)
  have hc (c : Bool) (t : Name) :=
    hs.decide_eq' (leftForm_poly ha (.const c) (pack_poly hu hv t))
  exact bor (band (alive_poly ha hu)
    (hs.decide_eq' (leftForm_poly ha (.const false) (pack_poly hu hu zero))))
    (band (edge_poly ha hu hv) (bor (bor (hc true one) (hc false two)) (hc true three)))

theorem checkR_poly : ComputableInPolyTime (fun i => checkR (a i) (s i)) enc encBool := by
  have hu := lo_poly ha (activeR_poly ha hs)
  have hv := hi_poly ha (activeR_poly ha hs)
  have hx := rank_poly ha hu hv
  have hc {x : α → Bool} (h : ComputableInPolyTime x enc encBool) (b : Bool) (t : Name) :=
    hs.decide_eq' (rightForm_poly ha h (.const b) (pack_poly hu hv t))
  exact band (edge_poly ha hu hv) (bor (bor (bor (hc hx false zero)
    (hc (bool_not.comp hx) false one)) (hc (.const false) true two))
    (hc (rank_poly ha hv hu) false three))

theorem A_poly : ComputableInPolyTime (fun i => flagA (a i) (s i)) enc encBool := by
  have hw := activeL_poly ha hs
  have ht := tag_poly ha hw
  exact ite_decide (ht.decide_eq' (.const two)) (bool_not.comp
    (rank_poly ha (lo_poly ha hw) (hi_poly ha hw)))
    (ite_decide (ht.decide_eq' (.const three))
      (rank_poly ha (hi_poly ha hw) (lo_poly ha hw)) (.const true))

theorem T_poly : ComputableInPolyTime (fun i => flagT (a i) (s i)) enc encBool := by
  have ht := tag_poly ha (activeL_poly ha hs)
  exact bor (ht.decide_eq' (.const two)) (ht.decide_eq' (.const three))

theorem leaf_poly : ComputableInPolyTime (fun i => leaf (a i) (s i)) enc encBool :=
  band ((tag_poly ha (activeL_poly ha hs)).decide_eq' (.const zero))
    ((computableInPolyTime_hasOddDegree fst_poly snd_poly).comp (ha.prod
      (lo_poly ha (activeL_poly ha hs))))

theorem forward_poly (x y : Bool) :
    ComputableInPolyTime (fun i => forward (a i) (s i) x y) enc encBits := by
  have hw := activeL_poly ha hs
  have ht := tag_poly ha hw
  have hu := lo_poly ha hw
  have hv := hi_poly ha hw
  have hm := neighbor_poly ha hu x
  refine ite_decide (ht.decide_eq' (.const zero))
    (ite' (bitsWordLt hu hm) (pack_poly hu hm zero) (pack_poly hm hu three)) ?_
  refine ite_decide (ht.decide_eq' (.const one))
    (bitsAppend hu (bitsAppend hv (ite_decide ((ComputableInPolyTime.const x).decide_eq'
      (rank_poly ha hu hv)) (.const zero) (.const one)))) ?_
  exact bitsAppend hu (bitsAppend hv (ite' (.const y (encOut := encBool)) (.const two)
    (ite_decide (ht.decide_eq' (.const two)) (.const one) (.const three))))

theorem backward_poly (c : Bool) :
    ComputableInPolyTime (fun i => backward (a i) (s i) c) enc encBits := by
  have hw := activeR_poly ha hs
  have ht := tag_poly ha hw
  have hu := lo_poly ha hw
  have hv := hi_poly ha hw
  refine ite' (.const c (encOut := encBool)) (bitsAppend hu (bitsAppend hv
    (ite_decide ?_ (.const one) (.const three)))) ?_
  · exact bor (ht.decide_eq' (.const zero)) (ht.decide_eq' (.const one))
  exact ite_decide (ht.decide_eq' (.const zero)) (pack_poly hu hu zero)
    (ite_decide (ht.decide_eq' (.const three)) (pack_poly hv hv zero) (pack_poly hu hv two))

end SmithOdd.Undirected.Book
