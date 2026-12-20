module
public import SmithOdd.BlockPoly

/-! Guarded Boolean transitions. The left boundary of each transition
gets a fresh copy of the guard and a separate description of its active
condition. Its right boundary uses the next transition's left description. -/
@[expose] public section
namespace SmithOdd.Pairing.Script
open Block Schedule

abbrev Step := ℕ × List Spec × Spec × Bool

def bit (t : Step) := t.1
def guard (t : Step) := t.2.1
def op (t : Step) := t.2.2.1
def reverse (t : Step) := t.2.2.2
def cold : Lit := (0,false)
def hot : Lit := (0,true)
def stop : Spec := (Block.choice,cold,cold,cold)
def blank : Step := (0,[],stop,false)

def Pass (v : Setting) (L : List Spec) := ∀ c ∈ L, eval c v true = true
def At (v : Setting) (t : Step) (s : Bool) := Pass v (guard t) ∧ eval (op t) v s = true
def Before (v : Setting) (t : Step) := At v t (reverse t)
def After (v : Setting) (t : Step) := At v t (!reverse t)
def Difference (v : Setting) (t : Step) := ¬ (Before v t ↔ After v t)
def Start (v : Setting) (L : List Step) := match L with
  | [] => False
  | t :: _ => Before v t

def Joins (v : Setting) (L : List Step) :=
  ∀ P t R, L = P ++ t :: R → (After v t ↔ Start v R)

def condition (c : Spec) (s : Bool) : List Spec :=
  if s then [c] else
    if c.1.1 && !c.1.2 then [(test,c.2.2.2,c.2.2.2,c.2.2.2)] else []

def boundary (t : Step) := guard t ++ condition (op t) (reverse t)
def next (L : List Step) : List Spec := match L with
  | [] => [stop]
  | t :: _ => boundary t

def chunk (t : Step) := boundary t ++ guard t ++ [op t]
def layout (L : List Step) := L.flatMap chunk ++ [stop]
def size (L : List Step) := (layout L).length
def blocks (L : List Step) := atSlot (layout L)
def index (j : ℕ) (L : List Spec) := List.range' j L.length

def emit (j : ℕ) (t : Step) (R : List Step) : Event :=
  (index j (boundary t),index (j+(boundary t).length) (guard t),
    j+(boundary t).length+(guard t).length,reverse t,index (j+(chunk t).length) (next R))

def offset (P : List Step) := (P.flatMap chunk).length
def eventsFrom (j : ℕ) (L : List Step) :=
  (List.range L.length).map fun i =>
    emit (j+offset (L.take i)) (L.getD i blank) (L.drop (i+1))

def events := eventsFrom 0

variable {L P R : List Step} {t : Step} {j : ℕ} {v : Setting}

theorem pass_append (v : Setting) (A B : List Spec) :
    Pass v (A ++ B) ↔ Pass v A ∧ Pass v B := by
  simp [Pass,or_imp,forall_and]

theorem condition_iff (v : Setting) (c : Spec) (s : Bool) :
    Pass v (condition c s) ↔ eval c v s = true := by
  rcases c with ⟨⟨_|_,_|_⟩,x,y,z⟩ <;> cases s <;> simp [condition,Pass,eval,test]

theorem boundary_iff (v : Setting) (t : Step) : Pass v (boundary t) ↔ Before v t := by
  rw [boundary,pass_append,condition_iff]; rfl

theorem next_iff (v : Setting) (L : List Step) : Pass v (next L) ↔ Start v L := by
  cases L with
  | nil => simp [next,Start,Pass,stop,eval,Block.choice]
  | cons t _ => exact boundary_iff v t

theorem length_chunk (t : Step) :
    (chunk t).length = (boundary t).length+(guard t).length+1 := by simp [chunk,Nat.add_assoc]

theorem events_cons (j : ℕ) (t : Step) (L : List Step) :
    eventsFrom j (t::L) = emit j t L :: eventsFrom (j+(chunk t).length) L := by
  simp only [eventsFrom,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
    Function.comp_def,List.take_zero,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero,
    List.getD_cons_succ,List.take_succ_cons,offset,List.flatMap_nil,List.length_nil,Nat.add_zero,
    List.flatMap_cons,List.length_append,Nat.add_assoc]

theorem events_length (L : List Step) : (events L).length = L.length := by
  simp [events,eventsFrom]

theorem layout_split (P : List Step) (t : Step) (R : List Step) :
    layout (P ++ t::R) = P.flatMap chunk ++ chunk t ++ layout R := by
  simp [layout]

theorem layout_prefix (L : List Step) : ∃ U, layout L = next L ++ U := by
  cases L with
  | nil => exact ⟨[],rfl⟩
  | cons t L => exact ⟨guard t ++ [op t] ++ layout L,by simp [layout,next,chunk]⟩

theorem events_split (P : List Step) (t : Step) (R : List Step) :
    ∃ A B, events (P ++ t::R) = A ++ emit (offset P) t R :: B ∧ A.length = P.length := by
  refine ⟨(events (P ++ t::R)).take P.length,(events (P ++ t::R)).drop (P.length+1),?_,?_⟩
  · let L := P ++ t::R
    have hl : P.length < (events L).length := by simp [L,events_length]
    have he : (events L)[P.length] = emit (offset P) t R := by
      simp [events,eventsFrom,L,List.getD_eq_getElem?_getD]
    have e := List.take_append_drop P.length (events L)
    rw [List.drop_eq_getElem_cons hl,he] at e
    exact e.symm
  · simp [events_length]

end SmithOdd.Pairing.Script
