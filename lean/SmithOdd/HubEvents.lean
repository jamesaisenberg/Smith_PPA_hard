module
public import SmithOdd.HubSections

/-! A guarded transition visits its guards, the old and new predicates,
and a single distinguished instruction. Each main block has two routes
from rest. Crossing the distinguished instruction changes routes. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function

/-- Initial matching, path to the first state, distinguished instruction,
and path to the second state. -/
abbrev Routes := Wiring × Wiring × Wire × Wiring
abbrev Table := ℕ → Routes

def base (r : Routes) := r.1
def left (r : Routes) := r.2.1
def center (r : Routes) := r.2.2.1
def right (r : Routes) := r.2.2.2

def route (r : Routes) (b : Bool) := if b then right r else left r
def side (r : Routes) (b : Bool) := (route r b).foldl step (base r)
def link (r : Routes) (b : Bool) := if b then undo (side r false) (center r) else center r
def retreat (r : Routes) (b : Bool) := inverse (base r) (route r b)

structure Good (r : Routes) : Prop where
  start : Sparse (base r)
  paths : ∀ b, legalWord (base r) (route r b) = true
  cross : legal (side r false) (center r) = true
  goal : SameMates (step (side r false) (center r)) (side r true)

variable {r : Routes}

theorem Good.simple {W cmds : Wiring} {c : Wire} (hw : Sparse W)
    (hl : legalWord W (cmds ++ [c]) = true) :
    Good (W,cmds,c,cmds ++ [c]) := by
  rw [legal_append,Bool.and_eq_true] at hl
  refine ⟨hw,?_,?_,?_⟩
  · rintro (_|_)
    · exact hl.1
    · exact (legal_append W cmds [c]).trans ((Bool.and_eq_true _ _).mpr hl)
  · exact (Bool.and_eq_true _ _).mp hl.2 |>.1
  · simp only [side,route,left,right,base,center,List.foldl_append,List.foldl_cons,
      List.foldl_nil,Bool.false_eq_true,ite_false,ite_true]
    exact .refl _

theorem Good.sparse (h : Good r) (b : Bool) : Sparse (side r b) :=
  (h.start.run (h.paths b)).1

theorem Good.transition (h : Good r) (b : Bool) :
    legalWord (side r b) [link r b] = true ∧
      SameMates (step (side r b) (link r b)) (side r (!b)) := by
  cases b with
  | false => exact ⟨by simp [legalWord,link,h.cross],h.goal⟩
  | true =>
    obtain ⟨hl,hm⟩ := (h.sparse false).undo_step h.cross
    have h' := (h.goal.legal_eq _).symm.trans hl
    exact ⟨by simp [legalWord,link,h'],(h.goal.symm.sparse_step
      (h.sparse true) ((h.sparse false).next h.cross) h').trans hm⟩

theorem Good.retreat (h : Good r) (b : Bool) :
    legalWord (side r b) (retreat r b) = true ∧
      SameMates ((retreat r b).foldl step (side r b)) (base r) :=
  h.start.back (h.paths b)

abbrev Keys := List ℕ
abbrev Event := Keys × Keys × ℕ × Bool × Keys

def old (q : Event) := q.1
def guards (q : Event) := q.2.1
def main (q : Event) := q.2.2.1
def rev (q : Event) := q.2.2.2.1
def new (q : Event) := q.2.2.2.2

def enable (T : Table) (L : Keys) : Jobs := L.map fun i => (i,right (T i))
def disable (T : Table) (L : Keys) : Jobs := L.reverse.map fun i => (i,retreat (T i) true)

def prefixJobs (T : Table) (q : Event) : Jobs :=
  enable T (guards q) ++ [(main q,route (T (main q)) (rev q))] ++ disable T (old q)

def suffixJobs (T : Table) (q : Event) : Jobs :=
  enable T (new q) ++ [(main q,retreat (T (main q)) (!rev q))] ++ disable T (guards q)

def distinguished (T : Table) (q : Event) := link (T (main q)) (rev q)
def event (T : Table) (q : Event) : Jobs :=
  prefixJobs T q ++ [(main q,[distinguished T q])] ++ suffixJobs T q

def programJobs (T : Table) (Q : List Event) := Q.flatMap (event T)

theorem programJobs_ne (T : Table) {Q : List Event} (h : Q ≠ []) : programJobs T Q ≠ [] := by
  obtain ⟨q,Q,rfl⟩ := List.exists_cons_of_ne_nil h
  simp [programJobs,event]

def beforeJobs (T : Table) (P : List Event) (q : Event) :=
  programJobs T P ++ prefixJobs T q

def afterJobs (T : Table) (q : Event) (Q : List Event) :=
  suffixJobs T q ++ programJobs T Q

theorem split_event (T : Table) (P : List Event) (q : Event) (Q : List Event) :
    programJobs T (P ++ q :: Q) = beforeJobs T P q ++ [(main q,[distinguished T q])] ++
      afterJobs T q Q := by
  simp [programJobs,beforeJobs,afterJobs,event]

variable {D : ℕ → Prop} {T : Table} {s t : Bank} {i n : ℕ}

theorem Valid.enter (hd : D i) (hg : Good (T i)) (b : Bool) (hs : s i = base (T i)) :
    Valid D s [(i,route (T i) b)] (update s i (side (T i) b)) := by
  refine .cons hd ?_ (.nil _)
  exact ⟨by simpa only [hs] using hg.paths b,by simpa using hg.sparse b,
    by simp [hs,side]; exact .refl _,fun j hj => (update_of_ne hj _ _).symm⟩

theorem Valid.cross (hd : D i) (hg : Good (T i)) (b : Bool) (hs : s i = side (T i) b) :
    Valid D s [(i,[link (T i) b])] (update s i (side (T i) (!b))) := by
  refine .cons hd ?_ (.nil _)
  obtain ⟨hl,hm⟩ := hg.transition b
  exact ⟨by simpa only [hs] using hl,by simpa using hg.sparse (!b),
    by simpa [hs] using hm,fun j hj => (update_of_ne hj _ _).symm⟩

theorem Valid.leave (hd : D i) (hg : Good (T i)) (b : Bool) (hs : s i = side (T i) b) :
    Valid D s [(i,retreat (T i) b)] (update s i (base (T i))) := by
  refine .cons hd ?_ (.nil _)
  obtain ⟨hl,hm⟩ := hg.retreat b
  exact ⟨by simpa only [hs] using hl,by simpa using hg.start,
    by simpa [hs] using hm,fun j hj => (update_of_ne hj _ _).symm⟩

end SmithOdd.Pairing.Schedule
