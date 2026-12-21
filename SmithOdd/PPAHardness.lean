module

public import SmithOdd.LeafMemoryCost
public import SmithOdd.HubVerifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section

/-!
# PPA-hardness of odd-degree SMITH

The undirected incidence lookup and the scheduled graph have already
been verified. Count ordinary occurrences of the selector and visit
them in reverse order. The emitted order is a binary index function,
so queries outside the used range do not cause a large unary loop.
-/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Network Tape Hub Turing.MultiTapeTM ComputableInPolyTime
variable (M : Books)

theorem reads_poly : ComputableInPolyTime (reads M) encKnown encKeys :=
  Grid.occ_poly (N_poly M) (rows_poly M) (Y_poly M)

theorem dirs_poly : ComputableInPolyTime (dirs M) encKnown (encList encBool) := by
  have he : dirs M = fun z => (reads M z).map (fun _ => true) := by
    funext z; simp [dirs]
  rw [he]
  exact (ComputableInPolyTime.map (ComputableInPolyTime.const true)).comp (reads_poly M)

private theorem reverse_poly {r : Known → Keys} (hr : ComputableInPolyTime r encKnown encKeys) :
    Names encKnown (fun z i => (r z).length - i) :=
  ((unary_to_binary.comp ((length_list encNat).comp hr)).comp
    (.fst encKnown encNat)).binary_sub' (.snd encKnown encNat)

theorem order_poly : Names encKnown (order M) := by
  unfold order
  exact reverse_poly (reads_poly M)

theorem readPlan_poly : ReadPlan.Poly encKnown (M := memory M) (readPlan M) where
  memory := memory_poly M
  index := by simp only [readPlan]; exact Y_poly M
  offset := by simp only [readPlan]; exact offsetY_poly M
  dirs := by simp only [readPlan]; exact dirs_poly M
  order := by simp only [readPlan]; exact order_poly M

theorem efficient (C : Trace M) : Scheduled.Poly (fun z => scheduled M z C) where
  selector := by simp only [scheduled]; exact readPlan_poly M
  trace := by simp only [scheduled]; exact C.poly
  slot := by simp only [scheduled]; exact slot_time M

end SmithOdd.Undirected.Book

namespace SmithOdd
open Cslib.Complexity Undirected

/-- Circuit LEAF reduces to the project's promised SMITH problem. -/
theorem leaf_reduces_SMITH_odd :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd := by
  obtain ⟨M⟩ := Book.uniform
  obtain ⟨C⟩ := Book.trace_uniform M
  exact Scheduled.reduction (fun z => Book.scheduled M z C) (Book.efficient M C)

/-- Odd-degree SMITH is PPA-hard under polynomial-time search reductions. -/
theorem SMITH_odd_ppaHard : PPAHardnessGoal :=
  Leaf_searchComplete.2.trans leaf_reduces_SMITH_odd

/-- Hardness also holds when the witness is a list of vertices. -/
theorem SMITH_odd_list_ppaHard : SearchHard @PPA encSMITH ListAnswer :=
  SMITH_odd_ppaHard.trans reduces_list

end SmithOdd
