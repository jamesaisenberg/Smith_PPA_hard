module

public import SmithOdd.LeafCost
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section

/-! Cost of the ordered child list, the physical read lists and
their fixed pairs. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Network Tape Hub Turing.MultiTapeTM ComputableInPolyTime
variable (M : Books)

theorem wire_poly : Names encKnown (wire M) :=
  Grid.key_poly ((labels_poly M).comp (.fst _ _)) ((targets_poly M).comp (.fst _ _)) (.snd _ _)

theorem Y_poly : ComputableInPolyTime (Y M) encKnown encNat :=
  lookup (wire_poly M) .id' (y_poly M)

theorem coords_poly : ComputableInPolyTime (coords M) encKnown encKeys := by
  have hn : ComputableInPolyTime (fun z => window 0 (spanL M z)) encKnown encKeys := by
    simp only [window,List.range'_eq_map_range]
    exact mapWithInput (Tape.enumerate (spanL_poly M))
      ((ComputableInPolyTime.const 1).binary_add' (.snd encKnown encNat))
  have hc : ComputableInPolyTime (fun z => names (copyR M z)) encKnown encKeys :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp (copyR_poly M)
  have hx := x_poly M
  have hy := y_poly M
  unfold coords; fun_prop

theorem children_poly : ComputableInPolyTime (children M) encKnown encKeys :=
  mapWithInput (coords_poly M) (wire_poly M)

theorem rows_poly : Grid.RowsPoly encKnown (physicalRows M) := by
  have hm := (labels_poly M).comp (.fst encKnown encNat)
  have hv := (targets_poly M).comp (.fst encKnown encNat)
  have hr := Block.ids_poly (array_poly M)
  exact (Grid.key_poly hm hv hr.fst').prod ((Grid.key_poly hm hv hr.snd'.fst').prod
    (Grid.key_poly hm hv hr.snd'.snd'))

private theorem more_cost {p a t i j : Known → ℕ}
    (hp : ComputableInPolyTime p encKnown encNat)
    (ha : ComputableInPolyTime a encKnown encNat)
    (ht : ComputableInPolyTime t encKnown encNat)
    (hi : ComputableInPolyTime i encKnown encNat)
    (hj : ComputableInPolyTime j encKnown encNat) :
    ComputableInPolyTime (fun z => MixedGrid.more (p z) ⟨a z,t z,i z,j z⟩) encKnown encEdgeList := by
  simp only [MixedGrid.more]
  fun_prop

theorem more_poly : ComputableInPolyTime (fun z =>
    MixedGrid.more (offsetY M z) (physicalInputs M z)) encKnown encEdgeList :=
  more_cost (offsetY_poly M) (lookup (wire_poly M) .id' (wireA_poly M))
    (lookup (wire_poly M) .id' (wireT_poly M)) (lookup (wire_poly M) .id' (x_poly M))
    (Y_poly M)

theorem slots_poly : ComputableInPolyTime (fun z =>
    MixedGrid.slots (N M z) (physicalRows M z) (physicalInputs M z)) encKnown encEdgeList :=
  (Grid.slots_poly (N_poly M) (rows_poly M)).listAppend' (more_poly M)

theorem indices_poly {α : Type} {enc : α ↪ List Bool} {S : α → Grid.Slots} {i : α → ℕ}
    (hs : ComputableInPolyTime S enc encEdgeList) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun z => Grid.indices (S z) (i z)) enc encKeys := by
  unfold Grid.indices
  refine (ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp
    (filterWithInput hs ?_)
  fun_prop

theorem occ_poly :
    ComputableInPolyTime (fun z : Known × ℕ => (memory M z.1).occ z.2)
      (encProd encKnown encNat) encKeys :=
  indices_poly ((slots_poly M).comp (.fst _ _)) (.snd _ _)

theorem count_poly : ComputableInPolyTime (fun z => MixedGrid.count (N M z)) encKnown encUnary :=
  ((ComputableInPolyTime.const 2).unary_add'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 12).prod
      (N_poly M)))).unary_add' (.const 19)

theorem fixed_poly :
    ComputableInPolyTime (fun z => (memory M z).fixed) encKnown encEdgeList := by
  have hw : ComputableInPolyTime (fun z => MixedGrid.width (N M z)) encKnown encNat :=
    (ComputableInPolyTime.const 2).binary_mul' (unary_to_binary.comp (count_poly M))
  have hl := Grid.left_poly (.snd encKnown encNat)
  have hp := Grid.left_poly (unary_to_binary.comp (N_poly M))
  change ComputableInPolyTime (fun z =>
    MixedGrid.fixed (N M z) (physicalRows M z) (physicalInputs M z)) _ _
  unfold MixedGrid.fixed MixedGrid.padding
  refine ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ?_
    (ComputableInPolyTime.listAppend' ?_ ?_)) ?_
  · unfold MixedGrid.spacers; fun_prop
  · unfold Grid.padding
    apply flatMapWithInput (Tape.enumerate (N_poly M))
    unfold Grid.pad; fun_prop
  · unfold MixedGrid.pads; fun_prop
  · apply flatMapWithInput (indices_poly (slots_poly M) (.const 0))
    simp only [signal,Bool.false_eq_true,ite_false]
    fun_prop

theorem memory_poly : Memory.Poly encKnown (memory M) where
  root := root_poly M
  children := children_poly M
  fixed := fixed_poly M
  occ := occ_poly M
  mode := Grid.mode_poly ((labels_poly M).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    ((run_poly M).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)

end SmithOdd.Undirected.Book
