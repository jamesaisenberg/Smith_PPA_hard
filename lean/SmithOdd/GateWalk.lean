module
public import SmithOdd.Net

/-! Reversible chains of transitions between two predicates. -/
@[expose] public section
namespace SmithOdd.Pairing.Script
open Block Schedule Net

def flip (t : Step) : Step := (bit t,guard t,op t,!reverse t)
def undo (L : List Step) := L.reverse.map flip

def Walk (v : Setting) : List Step → Prop → Prop → Prop
  | [], p, q => p ↔ q
  | t :: L, p, q => (p ↔ Before v t) ∧ Walk v L (After v t) q

variable {L M : List Step} {v : Setting} {s t u : Prop}

theorem Walk.left (h : Walk v L s t) (he : u ↔ s) : Walk v L u t := by
  cases L with
  | nil => exact he.trans h
  | cons _ _ => rw [Walk] at h ⊢; exact ⟨he.trans h.1,h.2⟩

theorem Walk.append (h : Walk v L s t) (h' : Walk v M t u) :
    Walk v (L ++ M) s u := by
  induction L generalizing s with
  | nil => exact h'.left h
  | cons a L ih =>
    rw [Walk] at h
    exact ⟨h.1,ih h.2⟩

theorem Walk.right (h : Walk v L s t) (he : t ↔ u) : Walk v L s u := by
  simpa using h.append (M := []) (u := u) he

@[simp] theorem before_flip (v : Setting) (a : Step) : Before v (flip a) ↔ After v a := Iff.rfl
@[simp] theorem after_flip (v : Setting) (a : Step) : After v (flip a) ↔ Before v a := by
  simp [Before,After,At,flip,guard,op,reverse]

theorem Walk.undo (h : Walk v L s t) : Walk v (Script.undo L) t s := by
  induction L generalizing s with
  | nil => exact Iff.symm h
  | cons a L ih =>
    rw [Walk] at h
    simp only [Script.undo,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact (ih h.2).append (M := [flip a]) ⟨(before_flip v a).symm,(after_flip v a).trans h.1.symm⟩

theorem Walk.start (h : Walk v L s False) : Start v L ↔ s := by
  cases L with
  | nil => exact Iff.symm h
  | cons _ _ => rw [Walk] at h; exact h.1.symm

theorem Walk.joins (h : Walk v L s False) : Joins v L := by
  rintro P a R rfl
  induction P generalizing s with
  | nil => rw [List.nil_append,Walk] at h; exact h.2.start.symm
  | cons _ _ ih => rw [List.cons_append,Walk] at h; exact ih h.2

end SmithOdd.Pairing.Script

namespace SmithOdd.Pairing.Net
open Block Schedule Script

def equation (g : Gate) : Spec := (Block.write,g.2.1,g.2.2,(g.1,false))
def zero (x : ℕ) : Spec := (test,(x,false),(x,false),(x,false))
def zeros (G : List Gate) := (names G).map zero
def eqs (G : List Gate) := G.map equation
def send (C : List Spec) (g : Gate) (R : List Gate) : Step :=
  (g.1,C ++ zeros R,equation g,false)
def writes (C : List Spec) : List Gate → List Step
  | [] => []
  | g :: R => send C g R :: writes (C ++ [equation g]) R

variable {G : List Gate} {C : List Spec} {v : Setting}

theorem pass_eqs (v : Setting) (G : List Gate) : Pass v (eqs G) ↔ Holds v G := by
  simp only [eqs,Pass,Holds,List.forall_mem_map]
  exact forall_congr' fun g => forall_congr' fun _ => by simp [equation,eval,Block.write,Block.read]

theorem pass_zeros (v : Setting) (G : List Gate) :
    Pass v (zeros G) ↔ ∀ x ∈ names G, v x = false := by
  simp [zeros,Pass,zero,eval,test,Block.read]

theorem writes_walk (v : Setting) (C : List Spec) (G : List Gate) :
    Walk v (writes C G) (Pass v C ∧ Pass v (zeros G)) (Pass v C ∧ Holds v G) := by
  induction G generalizing C with
  | nil => simp [writes,Walk,zeros,names,Pass,Holds]
  | cons g R ih =>
    rw [writes,Walk]
    constructor
    · simp only [Before,At,send,Script.guard,reverse,op,pass_append,pass_zeros,names,List.map_cons,
        List.forall_mem_cons,equation,eval,Block.write,Block.read]
      simp [and_left_comm,and_comm]
    refine ((ih (C ++ [equation g])).left (u := After v (send C g R)) ?_).right ?_
    · simp only [After,At,send,Script.guard,reverse,op,pass_append]
      simp only [Pass,List.forall_mem_singleton]; tauto
    · simp only [pass_append,Holds,List.forall_mem_cons,and_assoc]
      have h : Pass v [equation g] ↔ v g.1 = (Block.read v g.2.1 && Block.read v g.2.2) := by
        simp [Pass,equation,eval,Block.write,Block.read]
      rw [h]

@[simp] theorem writes_targets (C : List Spec) (G : List Gate) : targets (writes C G) = names G := by
  induction G generalizing C with
  | nil => rfl
  | cons g R ih =>
    change g.1 :: targets (writes (C ++ [equation g]) R) = g.1 :: names R
    rw [ih]

end SmithOdd.Pairing.Net
