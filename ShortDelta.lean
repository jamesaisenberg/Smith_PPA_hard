module

public import ShortCell

@[expose] public section

/-! Every action determines its effect on active tests without access to
the physical slot number. This synchronizes arbitrary execution splits. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits

def contribution (b : Sel) (s : Option Bool) : Visits.Bank :=
  match s with
  | none => 0
  | some d => {(b,d)}

theorem row_contribution (n : Node) (s : Option Bool) :
    active (row n s) = contribution n.2 s := by cases s <;> rfl

def prior (a : Action) := contribution (selector a) (src a)
def later (a : Action) := contribution (selector a) (dst a)
def contributions (P : List Action) (g : Action → Visits.Bank) :=
  (P.map g).sum

theorem add_contributions (P Q : List Action) (g : Action → Visits.Bank) :
    contributions (P++Q) g = contributions P g + contributions Q g := by
  simp [contributions]

variable {H J : State} {p : List Job} {A B : Visits.Bank} {P : List Action}
  {v : Setting} {L : List Center}

def Balance (A : Visits.Bank) (P : List Action) (B : Visits.Bank) :=
  A + contributions P later = B + contributions P prior

theorem Balance.append {C : Visits.Bank} {Q : List Action} (h : Balance A P B)
    (g : Balance B Q C) : Balance A (P++Q) C := by
  unfold Balance at *
  rw [add_contributions,add_contributions,←add_assoc,h]
  calc
    _ = B + contributions Q later + contributions P prior := by ac_rfl
    _ = _ := by rw [g]; ac_rfl

theorem slot_balance (h : Exec H p J) :
    Balance (active H) (p.map Prod.snd) (active J) := by
  induction h with
  | nil => rfl
  | append _ _ h₁ h₂ => rw [List.map_append]; exact h₁.append h₂
  | frame _ K ih =>
    unfold Balance at *
    rw [active_add,active_add,add_right_comm,ih,add_right_comm]
  | load n d | drop n d | turn n _ d =>
    simp only [Balance,contributions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,row_contribution,load,drop,turn,prior,later,selector,enter,leave,src,dst,
      Bool.false_eq_true,↓reduceIte]
    exact add_comm _ _

theorem run_balance (h : Runs v A P B L) : Balance A P B := by
  induction h with
  | nil => rfl
  | append _ _ h₁ h₂ => exact h₁.append h₂
  | install _ | remove _ =>
    simp only [Balance,contributions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,prior,later,selector,enter,leave,src,dst,contribution,Bool.false_eq_true,↓reduceIte]
  | center _ =>
    simp only [Balance,contributions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,prior,later,selector,fire,src,dst,contribution,start,Visits.stop]
    ac_rfl

theorem sync (h : Exec H p J) (g : Runs v (active H) (p.map Prod.snd) B L) :
    active J = B :=
  add_right_cancel ((slot_balance h).symm.trans (run_balance g))

end SmithOdd.Short.Slots
