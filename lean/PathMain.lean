import EightMinimum
import PathTrace
import PathCost
import PathEmit

/-! The actual matching word of the short construction has exactly the
claimed successful free holes. Here a passive assignment is supplied at
the exterior. Wiring all child rings into a single fixed graph, including
active holes, is a further step. -/
namespace SmithOdd.Short
open Undirected Pairing Pairing.Schedule OddPath Visits Turing.MultiTapeTM Cslib.Complexity
open SmithOdd.Short.Tape

variable (M : Networks) (z : Known)
local instance nonemptySpan : NeZero (Slots.span M z) := ⟨by unfold Slots.span; omega⟩

def PathOK (v : Setting) (j : ℕ) (loop : Bool) (s : ℕ → Bool) :=
  let N := Slots.span M z
  let W := Slots.input M z
  let cmds := Slots.commands M z
  Visits.free (script M z) j ∧
    Success (pin N 0) (fun i => pin N (Pairing.target cmds i))
      (fun i => pins N (stateAt W cmds i)) cmds.length (pins N (Slots.data M z v)) j loop s

theorem path_exact {v : Setting} (hv : v 0 = false) (j : ℕ) (loop : Bool) (s : ℕ → Bool) :
    PathOK M z v j loop s ↔
    j = 124 ∧ loop = false ∧
      (∀ i ≤ OddPath.T (Slots.commands M z).length, s i = omitEdge j i) ∧
    ∃ u, change z.val u true false ∧
      Pairing.Net.bits v 0 (Tape.size M z) = publicTape M z u := by
  obtain ⟨hw,hl,hd,len,ht⟩ := Slots.root_trace M z hv
  exact public_hole M z hv hw hl hd len ht j loop s

def PathTape (w : Name) :=
  ∃ v : Setting, v 0 = false ∧ Pairing.Net.bits v 0 (Tape.size M z) = w ∧
    ∃ j loop s, PathOK M z v j loop s

def OtherPathTape (w : Name) := PathTape M z w ∧ w ≠ publicTape M z (knownKey z)

theorem path_tape_iff (w : Name) : PathTape M z w ↔ Accepted M z w := by
  constructor
  · rintro ⟨v,hv,rfl,j,loop,s,hs⟩
    exact (accepted_iff M z _).mpr ((path_exact M z hv j loop s).mp hs).2.2.2
  · intro ha
    have ht := (accepted_iff M z w).mp ha
    obtain ⟨v,hv,hw,_⟩ := ha
    refine ⟨v,hv,hw,124,false,omitEdge 124,(path_exact M z hv ..).mpr
      ⟨rfl,rfl,fun _ _ => rfl,?_⟩⟩
    rw [hw]; exact ht

theorem otherPathHard : SearchHard @PPA encKnown (OtherPathTape M) := by
  have eq : OtherPathTape M = Another M := by
    funext a w
    apply propext
    rw [OtherPathTape,path_tape_iff,Another]
  rw [eq]; exact hard M

end SmithOdd.Short
#print axioms SmithOdd.Short.path_exact
#print axioms SmithOdd.Short.otherPathHard
