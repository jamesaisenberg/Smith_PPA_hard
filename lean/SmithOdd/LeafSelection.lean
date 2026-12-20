module

public import SmithOdd.LeafSource

/-!
Eight-edge subdivision and its single public test. The three-valued pair
represents the padded set of R colors. All formulas use the actual two
bits of the R color, so the guard also handles the unused code 11.
-/
@[expose] public section
namespace SmithOdd.Undirected

open Cslib.Complexity Turing.MultiTapeTM

inductive Pair where
  | p01 | p02 | p12
  deriving DecidableEq

def Pair.A : Pair → Bool
  | .p02 => false
  | _ => true

def Pair.T : Pair → Bool
  | .p01 => false
  | _ => true

def Pair.contains (s : Pair) (x y : Bool) : Bool :=
  match s with
  | .p01 => !y
  | .p02 => !x
  | .p12 => x ^^ y

def guard (s : Pair) (x : Bool) := s.A || !x
def free (s : Pair) (y : Bool) := s.A && !y
def pulse (s : Pair) (x : Bool) := s.T && !x
def select (s : Pair) (x y : Bool) :=
  guard s x && (free s y ^^ pulse s x)

theorem before_select (s : Pair) (x y : Bool) :
    (guard s x && free s y) = free s y := by
  cases s <;> cases x <;> cases y <;> decide

theorem select_eq (s : Pair) (x y : Bool) : select s x y = s.contains x y := by
  cases s <;> cases x <;> cases y <;> decide

theorem select_difference (s : Pair) (x y : Bool) :
    (free s y ^^ select s x y) = (guard s x && pulse s x) := by
  cases s <;> cases x <;> cases y <;> decide

theorem padded_choice (x y : Bool) :
    (select .p01 x y = true ∧ x = true) ↔ x = true ∧ y = false := by
  cases x <;> cases y <;> decide

def live (a : Input) (u : Name) : Prop :=
  u.length = a.1 ∧ ∃ v, adj a u v = true

theorem odd_live {a : Input} {u : Name}
    (hlen : u.length = a.1) (h : oddAt a u = true) : live a u := by
  refine ⟨hlen,?_⟩
  by_cases h1 : adj a u (fstN (a,u)) = true
  · exact ⟨_,h1⟩
  · refine ⟨sndN (a,u),?_⟩
    unfold oddAt hasOddDegree at h
    unfold adj at h1 ⊢
    simp [h1] at h
    exact h.1

theorem adj_len {a : Input} {u v : Name} (h : adj a u v = true) : v.length = a.1 := by
  rcases eq_or_eq_of_undirectedEdge h with rfl | rfl <;> exact length_evalCircuitCode _ _ _

/-- Slot 1 is used only for a second distinct confirmed neighbor. -/
def rank (a : Input) (u v : Name) : Bool :=
  adj a u (fstN (a,u)) && decide (v ≠ fstN (a,u))

structure Edge (a : Input) where
  lo : Name
  hi : Name
  sorted : lo < hi
  valid : adj a lo hi = true

inductive Left (a : Input) where
  | original (u : Name)
  | two (e : Edge a)
  | four (e : Edge a)
  | six (e : Edge a)

variable {a : Input}

def Left.name : Left a → Name
  | .original u => u
  | .two e | .four e | .six e => e.lo

def Left.ok : Left a → Prop
  | .original u => live a u
  | _ => True

def Left.leaf : Left a → Bool
  | .original u => oddAt a u
  | _ => false

def Left.colors : Left a → Pair
  | .original _ | .two _ => .p01
  | .four e => if rank a e.lo e.hi then .p02 else .p12
  | .six e => if rank a e.hi e.lo then .p12 else .p02

def Left.color : Left a → Bool
  | .two _ | .six _ => true
  | _ => false

structure Event (a : Input) where
  l : Left a
  x : Bool
  y : Bool

def eventOf (a : Input) (u : Name) : Event a := ⟨.original u,true,false⟩
def initial (z : Known) := eventOf z.val (zeroVertex z.val.1)

def prior (e : Event a) : Prop := e.l.ok ∧ select e.l.colors e.x e.y = true
def clause (e : Event a) := !e.l.leaf || !e.x
def TestChange (e : Event a) : Prop := prior e ∧ clause e = false

theorem testChange_iff (e : Event a) :
    TestChange e ↔ e.l.name.length = a.1 ∧ oddAt a e.l.name = true ∧
        e = eventOf a e.l.name := by
  rcases e with ⟨l,x,y⟩
  cases l with
  | original u =>
    change ((live a u ∧ select .p01 x y = true) ∧ (!oddAt a u || !x) = false) ↔
      u.length = a.1 ∧ oddAt a u = true ∧
      Event.mk (.original u) x y = Event.mk (.original u) true false
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Event.mk.injEq, true_and]
    constructor
    · rintro ⟨⟨hl,hs⟩,ho,hx⟩
      exact ⟨hl.1,ho,(padded_choice x y).mp ⟨hs,hx⟩⟩
    · rintro ⟨hlen,ho,rfl,rfl⟩
      exact ⟨⟨odd_live hlen ho,rfl⟩,ho,rfl⟩
  | _ => simp [TestChange, clause, Left.leaf, eventOf]

theorem supplied (z : Known) : TestChange (initial z) :=
  (testChange_iff _).mpr ⟨length_zeroVertex _,z.property,rfl⟩

theorem other_change_iff (z : Known) (e : Event z.val) :
    TestChange e ∧ e ≠ initial z ↔ Other z e.l.name ∧ e = eventOf z.val e.l.name := by
  rw [testChange_iff, other_iff]
  constructor
  · rintro ⟨⟨hlen,ho,he⟩,hne⟩
    exact ⟨⟨hlen,ho,fun h => hne (he.trans (congrArg (eventOf z.val) h))⟩, he⟩
  · rintro ⟨⟨hlen,ho,hne⟩,he⟩
    exact ⟨⟨hlen,ho,he⟩,fun h => hne (congrArg (fun x => x.l.name) h)⟩

def pack (e : Event a) := e.x :: e.y :: e.l.name
def FindChange (z : Known) (w : Name) : Prop :=
  ∃ e, TestChange e ∧ e ≠ initial z ∧ w = pack e

theorem change_witness (z : Known) {u : Name} (hu : Other z u) :
    FindChange z (pack (eventOf z.val u)) := by
  obtain ⟨h,hn⟩ := (other_change_iff z (eventOf z.val u)).mpr ⟨hu,rfl⟩
  exact ⟨_,h,hn,rfl⟩

theorem change_sound (z : Known) {w : Name} (h : FindChange z w) : Other z (w.drop 2) := by
  obtain ⟨e,he,hn,rfl⟩ := h
  exact ((other_change_iff z e).mp ⟨he,hn⟩).1

theorem changes_reduction : SearchReducible encKnown encKnown Other FindChange := by
  refine ⟨id, fun p => p.2.drop 2, .id', ?_, ?_, fun a w h => change_sound a h⟩
  · fun_prop
  · intro z hz
    obtain ⟨u,hu⟩ := mem_searchDomain.mp hz
    exact mem_searchDomain.mpr ⟨_,change_witness z hu⟩

theorem changes_hard : SearchHard @PPA encKnown FindChange :=
  other_hard.trans changes_reduction

theorem change_total : IsTotalSearch FindChange := by
  intro z
  obtain ⟨u,hu⟩ := isTotalSearch_Leaf z.val
  exact ⟨_,change_witness z hu⟩

end SmithOdd.Undirected
