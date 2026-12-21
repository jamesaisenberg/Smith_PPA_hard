import PathMain
import Share
/-! The allocation, data read and execution facts needed for sharing. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Network
open Pairing.Net (Gate names)
open Pairing.Script (hot cold)
variable (M : Networks) (z : Known)

theorem positions :
    left M z 4 = 2 ∧ left M z 0 = 28 ∧
    (table M z)[0]? = some (Y M z) ∧ (table M z)[1]? = some (X M z) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem only_control (n : Node) (hn : n ∈ table M z) :
    n = Y M z ∨ n.2.1 = cold ∨ n.2.1 = hot := by
  simp only [table,List.mem_append,List.mem_cons,List.not_mem_nil,List.mem_map] at hn
  rcases hn with ((h|h)|h)
  · rcases h with rfl|rfl|rfl|rfl|rfl|h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · contradiction
  · obtain ⟨g,_,rfl⟩ := h
    exact .inr (.inr rfl)
  · obtain ⟨g,_,rfl⟩ := h
    exact .inr (.inr rfl)

theorem borrowed_input (v : Setting) :
    (inputs (beginX M z))[0]? = some (chooseY M z).1 ∧
    (inputs (beginX M z))[1]? = some (y M z,false) ∧
    (localData v (beginX M z)).take 4 =
      [(0,25)] ++ signal 1 (Block.read v (chooseY M z).1) := by
  refine ⟨rfl,rfl,?_⟩
  change (Fast.data _ (Block.read v (chooseY M z).1) _ _).take 4 = _
  unfold Fast.data
  cases Block.read v (chooseY M z).1 <;> rfl

/-- Both choices are installed at different times. In the state just
before Y turns, X has been dropped, so the shared slot is idle. -/
theorem before_Y :
    Exec (reg M z pre off off on off) ((pFront M z).take 3)
      (reg M z off pre off on off) ∧
    (pFront M z)[3]? = some (turn (Y M z) (y M z) false) := by
  refine ⟨?_,rfl⟩
  have h := ((Exec.turn (X M z) (x M z) false).both (.load (Y M z) false)).append
    ((Exec.drop (X M z) true).frame (row (Y M z) pre))
  exact (((h.frame (row (V M z) off)).frame (row (L M z) on)).frame (row (C M z) off))

end SmithOdd.Short.Slots
#print axioms SmithOdd.Short.Slots.positions
#print axioms SmithOdd.Short.Slots.only_control
#print axioms SmithOdd.Short.Slots.borrowed_input
#print axioms SmithOdd.Short.Slots.before_Y
