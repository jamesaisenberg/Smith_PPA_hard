module
public import SmithOdd.FiniteWord

/-! The three local storage words have no physical exits in their respective
eight-contact exteriors. This includes every intermediate row, with the actual
fixed wiring and unsuppressed pair of gaps. -/
@[expose] public section
namespace SmithOdd.Pairing
open Network Tape

theorem state_mem (W cmds : Wiring) (i : ℕ) : stateAt W cmds i ∈ history W cmds := by
  induction cmds generalizing W i with
  | nil => simp [stateAt,history]
  | cons cmd cs ih =>
    rw [history]
    cases i with
    | zero => exact .head _
    | succ i => exact .tail _ (ih (step W cmd) i)

theorem displayed_mem (W : Wiring) (first : Wire) (cmds : Wiring) (last : Wire) (i : ℕ) :
    displayed W first cmds last i ∈ history W (first :: (cmds ++ [last])) := by
  unfold displayed atRow
  split_ifs with h h'
  · rw [history]; exact .head _
  · rw [history]
    apply List.mem_cons_of_mem
    have hh := state_mem (step W first) (cmds ++ [last]) (i-1)
    rwa [stateAt,List.take_append_of_le_length (by omega : i-1 ≤ cmds.length)] at hh
  · have hh := state_mem W (first :: (cmds ++ [last])) (first :: (cmds ++ [last])).length
    rw [stateAt,List.take_length,List.foldl_cons,List.foldl_append] at hh
    exact hh

def Silent (E : Wiring) (first : Wire) (cmds : Wiring) :=
  ∀ j, j%2 = 1 → j < 2*cmds.length+6 →
    ¬ Ring.Physical (2*cmds.length+6) j (atLeg cmds.length)
        (compiled 8 initial8 first cmds E)

theorem silent_of_check {E : Wiring} {first last : Wire} {cmds : Wiring}
    (h : childCheck E (first :: (cmds ++ [last])) = true) (hx : last.1 = 1) :
    Silent E first cmds := by
  simp only [childCheck,Bool.and_eq_true,List.all_eq_true] at h
  have hw : Matches 8 initial8 := matching_sound (by decide +kernel)
  have he := matching_sound h.1.1.1
  have joined (i : ℕ) : Joined (pins 8 (displayed initial8 first cmds last i) ++ pins 8 E) :=
    (oneCircuit_sound (h.2 _ (displayed_mem _ _ _ _ i)).2).joined
  intro j hj hl
  rw [show j = 2*(j/2)+1 by omega,finite_exit hw h.1.1.2 (show last.1 = partner 0 initial8 from hx)
    he (by omega)]
  exact fun hn => hn (iff_of_true (joined _) (joined _))

theorem later_silent :
    Silent [(0,7),(1,2),(3,4),(5,6)] (2,3) [(4,5),(6,7)] :=
  silent_of_check (last := (1,3)) forward_read rfl

theorem earlier_silent :
    Silent [(0,2),(1,7),(3,4),(5,6)] (5,4) [(3,2),(7,6)] :=
  silent_of_check (last := (1,4)) backward_read rfl

theorem special_silent :
    Silent [(0,7),(1,2),(3,5),(4,6)] (5,4) [(3,2),(1,4),(6,7),(4,3)] :=
  silent_of_check (last := (1,7)) special_read rfl

end SmithOdd.Pairing
