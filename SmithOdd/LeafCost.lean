module

public import SmithOdd.LeafSchedule
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section

/-! Uniform cost of installing the selector in the event list,
assembling its routes, and compiling the root word. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Network Tape Hub Turing.MultiTapeTM ComputableInPolyTime
variable (M : Books)

theorem N_poly : ComputableInPolyTime (N M) encKnown encUnary := Script.size_poly (program_poly M)
theorem array_poly : Block.Poly encKnown (array M) := blocks_poly (program_poly M)
theorem targets_poly : ComputableInPolyTime (fun z => targets (program M z)) encKnown encKeys :=
  Script.targets_poly (program_poly M)

theorem offsetY_poly : ComputableInPolyTime (offsetY M) encKnown encNat :=
  Grid.left_poly (unary_to_binary.comp (N_poly M))

theorem initial_poly :
    ComputableInPolyTime (fun z => MixedGrid.initial (N M z)) encKnown encEdgeList := by
  have hu := ((ComputableInPolyTime.const 2).unary_add'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 12).prod
      (N_poly M)))).unary_add' (.const 19)
  have hi := (ComputableInPolyTime.const 2).binary_mul' (.snd encKnown encNat)
  exact mapWithInput (Tape.enumerate hu) (hi.prod (hi.binary_add' (.const 1)))

theorem addr_poly : AddressPoly encKnown (addr M) := by
  have hn := (unary_to_binary.comp (N_poly M)).comp (.fst encKnown encNat)
  have hi := ComputableInPolyTime.snd encKnown encNat
  have hp := Grid.left_poly hn
  exact ite_decide (hi.decide_eq' hn) (hp.prod (hp.binary_add' (.const 38))) Grid.address_poly

theorem extra_table_poly :
    ComputableInPolyTime (fun z => SelectorBlock.Interval.relocate (offsetY M z) SelectorBlock.routes)
      encKnown encRoutes := by
  have h : ComputableInPolyTime (fun _ : Known => SelectorBlock.routes) encKnown encRoutes :=
    .const _
  have hn : Names encKnown (fun z => SelectorBlock.Interval.shift (offsetY M z)) := by
    have hi := ComputableInPolyTime.snd encKnown encNat
    exact ite_decide (hi.decide_eq' (.const 0)) (.const 0)
      (((offsetY_poly M).comp (.fst _ _)).binary_add' hi)
  exact (rename_poly hn h.fst').prod ((rename_poly hn h.snd'.fst').prod
    (((lookup hn .id' h.snd'.snd'.fst'.fst').prod (lookup hn .id' h.snd'.snd'.fst'.snd')).prod
      (rename_poly hn h.snd'.snd'.snd')))

theorem table_poly : TablePoly encKnown (table M) := by
  have hn := (unary_to_binary.comp (N_poly M)).comp (.fst encKnown encNat)
  have hi := ComputableInPolyTime.snd encKnown encNat
  exact ite_decide (hi.decide_eq' hn) ((extra_table_poly M).comp (.fst _ _))
    (Block.table_poly (array_poly M))

theorem replace_poly {q : Known → Schedule.Event}
    (h : ComputableInPolyTime q encKnown encEvent) :
    ComputableInPolyTime (fun z => MixedGrid.replace (N M z) (q z)) encKnown encEvent :=
  by
  have hd : ComputableInPolyTime (fun z => (guards (q z)).tail) encKnown encKeys := by
    simpa [guards] using listDropWithInput h.snd'.fst' (.const 1)
  exact h.fst'.prod (hd.prod
    ((unary_to_binary.comp (N_poly M)).prod h.snd'.snd'.snd'))

theorem run_poly : ComputableInPolyTime (run M) encKnown encEvents := by
  let d : Schedule.Event := ([],[],0,false,[])
  have he : run M = fun z => (events (program M z)).getD 0 d ::
      MixedGrid.replace (N M z) ((events (program M z)).getD 1 d) ::
        (events (program M z)).drop 2 := by
    funext z; rw [run_eq,original_events]; rfl
  rw [he]
  have hs := events_poly (program_poly M)
  have h0 := listGetDWithInput hs (.const 0) d
  have h1 := replace_poly M (listGetDWithInput hs (.const 1) d)
  have h2 := listDropWithInput hs (.const 2)
  fun_prop

theorem labels_poly : ComputableInPolyTime (labels M) encKnown encKeys :=
  marks_poly (addr_poly M) (table_poly M) (run_poly M)

theorem slot_time : ComputableInPolyTime (publicSlot M) encKnown encNat :=
  listGetDWithInput (labels_poly M) (.const 2) 0

theorem root_poly : Word.Poly encKnown (fun z => (memory M z).root) :=
  Plan.root_poly (layoutPlan M) (initial_poly M) (addr_poly M) (table_poly M)
    (Script.first_poly (program_poly M) (fun z => by simp [program])) (run_poly M)

end SmithOdd.Undirected.Book
