module

public import SmithOdd.LeafStored
public import SmithOdd.MixedPlan

@[expose] public section

/-! Instantiate the mixed grid on every normalized input. Event 1
is the selector, event 2 the only public check (zero-based indexing). -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def N := Script.size (program M z)
def array := blocks (program M z)
def signals : MixedGrid.Inputs := ⟨A M z,T M z,x M z,y M z⟩
def table := MixedGrid.routes (N M z) (array M z)
def addr := MixedGrid.address (N M z)
def data := MixedGrid.bank (N M z) (array M z) (signals M z)
def run := MixedGrid.install (N M z) (events (program M z))
def layoutPlan : Plan (MixedGrid.width (N M z)) (MixedGrid.initial (N M z))
    (MixedGrid.domain (N M z)) (table M z) (addr M z) (run M z) :=
  MixedGrid.plan (Script.plan (L := program M z) (by simp [program]))

def opening := Script.emit (offset []) (first M z) (pivot M z :: rest M z)
def placeholder := Script.emit (offset [first M z]) (pivot M z) (rest M z)
def selector := MixedGrid.replace (N M z) (placeholder M z)
def checkEvent := Script.emit (offset [first M z,pivot M z]) (publicStep M z)
  (forwardWrites M z ++ Script.undo (backSteps M z))
def suffix := eventsFrom (offset [first M z,pivot M z]) (rest M z)

theorem original_events : events (program M z) =
    opening M z :: placeholder M z :: suffix M z := by
  simp only [events,program,events_cons,opening,placeholder,suffix,offset,List.flatMap_cons,
    List.flatMap_nil,List.length_nil,List.length_append,Nat.zero_add,Nat.add_zero]

theorem run_eq : run M z = opening M z :: selector M z :: suffix M z := by
  rw [run,original_events]; rfl

theorem check_at : ∃ R, run M z = [opening M z,selector M z] ++ checkEvent M z :: R := by
  rw [run_eq,suffix,rest,events_cons]; exact ⟨_,rfl⟩

theorem selector_route : table M z (main (selector M z)) =
    SelectorBlock.Interval.relocate (Grid.left (N M z)) SelectorBlock.routes :=
  MixedGrid.last _ _

variable {v : Setting}

theorem selector_boundary (hv : v 0 = false) :
    SelectorBlock.Boundary (table M z) (judge (addr M z) (data M z v)) (selector M z)
      (Pass v (source M z)) (v (A M z)) (v (T M z)) (v (x M z)) (v (y M z)) := by
  have he : program M z = [first M z] ++ pivot M z :: rest M z := rfl
  have hp := MixedGrid.regular_at he
  have hs := SelectorBlock.Interval.side_test (MixedGrid.big (N M z))
    (v (A M z)) (v (T M z)) (v (x M z)) (v (y M z))
  have hr := SelectorBlock.outcomes (v (A M z)) (v (T M z)) (v (x M z)) (v (y M z))
  have hF : judge (addr M z) (data M z v) (main (selector M z)) =
      SelectorBlock.Interval.testAt (Grid.left (N M z))
        (v (A M z)) (v (T M z)) (v (x M z)) (v (y M z)) :=
    MixedGrid.last_test _ _ (signals M z) v
  refine ⟨?_,?_,rfl,?_,?_,?_⟩
  · rw [hF,selector_route]
    exact (hs false).trans hr.1
  · rw [hF,selector_route]
    exact (hs true).trans hr.2.1
  · exact (MixedGrid.revised_guard (I := signals M z) he
      (show Script.guard (pivot M z) = needA M z :: guardY M z from rfl)).trans
        (selector_guard M z v)
  · exact (MixedGrid.tests (I := signals M z) hp.before).trans
      ((old_iff he).trans (selector_before M z v))
  exact (MixedGrid.tests (I := signals M z) hp.after).trans
    ((new_iff he).trans (selector_after M z hv))

theorem run_correct (hv : v 0 = false) :
    ∀ q ∈ run M z, Correct (judge (addr M z) (data M z v)) (table M z) q := by
  rw [run_eq]
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact MixedGrid.regular_correct (I := signals M z)
      (show program M z = [] ++ first M z :: pivot M z :: rest M z from rfl) (enter M z v).2
  rcases List.mem_cons.mp hq with rfl|hq
  · exact (selector_boundary M z hv).correct
  obtain ⟨U,V,h⟩ := List.mem_iff_append.mp hq
  have he : events (program M z) =
      (opening M z :: placeholder M z :: U) ++ q :: V := by rw [original_events,h]; rfl
  obtain ⟨P,t,R,hp,hl,rfl⟩ := Script.reflect he
  apply MixedGrid.regular_correct (I := signals M z) hp
  rcases P with _|⟨_,_|⟨_,P⟩⟩
  · simp at hl
  · simp at hl
  have hh := (List.cons.inj (List.cons.inj hp).2).2
  exact (rest_walk M z hv).joins P t R hh

theorem ends_false (M : Books) (z : Known) (v : Setting) :
    ¬ listPass (judge (addr M z) (data M z v)) (table M z) (layoutPlan M z).first ∧
    ¬ listPass (judge (addr M z) (data M z v)) (table M z) (layoutPlan M z).last := by
  have h : program M z ≠ [] := by simp [program]
  exact ⟨fun ht => (enter M z v).1 ((MixedGrid.first_iff (I := signals M z) (v := v) h).mp ht),
    MixedGrid.last_false (I := signals M z) h⟩

variable {M z} {ids : List ℕ} {b : ℕ → Bool}

theorem Aligned.physical (h : Aligned M z ids b v) (C : Trace M) :
    Payload.Boundaries z.val ids (C.code z) b (judge (addr M z) (data M z v))
      (table M z) (checkEvent M z) := by
  have he : program M z = [first M z,pivot M z] ++ publicStep M z ::
      (forwardWrites M z ++ Script.undo (backSteps M z)) := rfl
  have hp := MixedGrid.regular_at he
  have hj := (rest_walk M z h.zero).joins [] (publicStep M z)
    (forwardWrites M z ++ Script.undo (backSteps M z)) rfl
  exact h.boundaries C
    ((MixedGrid.tests (I := signals M z) hp.before).trans (old_iff he))
    ((MixedGrid.tests (I := signals M z) hp.after).trans ((new_iff he).trans hj.symm))

end SmithOdd.Undirected.Book
