import SmithOdd.Source

/-! Directed logical stage, on the actual predecessor and successor flags
in Frontier's endOfLineRel. A key is a color and a name. -/
namespace SmithOdd.Logic
open Cslib.Complexity

variable {α : Type} (n : α → ℕ) (P S : α × List Bool → List Bool) (a : α)
abbrev Key := Bool × List Bool

/-- At a subdivision both flags equal the outgoing flag of its tail. -/
def incoming (v : Key) : Bool :=
  if v.1 then hasOut n P S a v.2 else hasIn n P S a v.2

def outgoing (v : Key) : Bool := hasOut n P S a v.2

def live (v : Key) : Prop :=
  v.2.length = n a ∧ (incoming n P S a v = true ∨ outgoing n P S a v = true)

def nextKey (S : α × List Bool → List Bool) (a : α) (v : Key) : Key :=
  (!v.1, if v.1 then S (a,v.2) else v.2)

def prevKey (P : α × List Bool → List Bool) (a : α) (v : Key) : Key :=
  (!v.1, if v.1 then v.2 else P (a,v.2))

def Forward (v w : Key) : Prop :=
  live n P S a v ∧ (if v.1 = w.1 then v = w else
    outgoing n P S a v = true ∧ nextKey S a v = w)

def Backward (v w : Key) : Prop :=
  live n P S a w ∧ (if v.1 = w.1 then v = w else
    incoming n P S a w = true ∧ prevKey P a w = v)

theorem arc_forward (hS : ∀ u, u.length = n a → (S (a,u)).length = n a)
    (v : Key) (hlen : v.2.length = n a) (h : outgoing n P S a v = true) :
    incoming n P S a (nextKey S a v) = true ∧ prevKey P a (nextKey S a v) = v ∧
    (nextKey S a v).2.length = n a := by
  rcases v with ⟨_ | _, u⟩
  · exact ⟨h, rfl, hlen⟩
  · change hasOut n P S a u = true at h
    refine ⟨hasIn_of_hasOut h, ?_, hS u hlen⟩
    simp only [hasOut, decide_eq_true_eq] at h
    exact Prod.ext rfl h.1

theorem arc_backward (hP : ∀ u, u.length = n a → (P (a,u)).length = n a)
    (w : Key) (hlen : w.2.length = n a) (h : incoming n P S a w = true) :
    outgoing n P S a (prevKey P a w) = true ∧ nextKey S a (prevKey P a w) = w ∧
    (prevKey P a w).2.length = n a := by
  rcases w with ⟨_ | _, u⟩
  · change hasIn n P S a u = true at h
    refine ⟨hasOut_of_hasIn h, ?_, hP u hlen⟩
    simp only [hasIn, decide_eq_true_eq] at h
    exact Prod.ext rfl h.1
  · exact ⟨h, rfl, hlen⟩

/-- Both directions give the same predicate, even on invalid keys. -/
theorem middle (hP : ∀ u, u.length = n a → (P (a,u)).length = n a)
    (hS : ∀ u, u.length = n a → (S (a,u)).length = n a) (v w : Key) :
    Forward n P S a v w ↔ Backward n P S a v w := by
  unfold Forward Backward
  by_cases h : v.1 = w.1
  · simp only [ite_eq_left h]
    constructor <;> rintro ⟨hv, rfl⟩ <;> exact ⟨hv, rfl⟩
  · simp only [ite_eq_right h]
    constructor
    · rintro ⟨hv, hout, rfl⟩
      obtain ⟨hi, hp, hl⟩ := arc_forward n P S a hS v hv.1 hout
      exact ⟨⟨hl, Or.inl hi⟩, hi, hp⟩
    · rintro ⟨hw, hi, rfl⟩
      obtain ⟨ho, hn, hl⟩ := arc_backward n P S a hP w hw.1 hi
      exact ⟨⟨hl, Or.inr ho⟩, ho, hn⟩

/-- Public exit data. The opposite name and trace are fixed to zero. -/
structure Event where
  source : Bool
  key : Key
  clause : Bool
  otherColor : Bool
  deriving DecidableEq

def Public (e : Event) : Prop :=
  live n P S a e.key ∧ e.clause = e.key.1 ∧ e.otherColor = (!e.clause) ∧
    (if e.source then incoming n P S a e.key else outgoing n P S a e.key) = false

def eventOf (u : List Bool) : Event :=
  ⟨hasOut n P S a u, (false,u), false, true⟩

def Endpoint (u : List Bool) : Prop :=
  u.length = n a ∧ hasIn n P S a u ≠ hasOut n P S a u

theorem public_iff (e : Event) :
    Public n P S a e ↔ Endpoint n P S a e.key.2 ∧ e = eventOf n P S a e.key.2 := by
  rcases e with ⟨src, ⟨color, u⟩, idx, other⟩
  simp only [Public, live, incoming, outgoing, Endpoint, eventOf, Event.mk.injEq, Prod.mk.injEq]
  cases color <;> cases src <;> cases hi : hasIn n P S a u <;>
    cases ho : hasOut n P S a u <;> simp_all

theorem public_eventOf (u : List Bool) :
    Public n P S a (eventOf n P S a u) ↔ Endpoint n P S a u := by
  rw [public_iff]
  exact ⟨fun h => h.1, fun h => ⟨h,rfl⟩⟩

/-- No subdivision vertex or isolated name generates an exit. -/
def publicEquiv : {e // Public n P S a e} ≃ {u // Endpoint n P S a u} where
  toFun e := ⟨e.val.key.2, ((public_iff n P S a e.val).mp e.property).1⟩
  invFun u := ⟨eventOf n P S a u.val, (public_eventOf n P S a u.val).mpr u.property⟩
  left_inv e := Subtype.ext ((public_iff n P S a e.val).mp e.property).2.symm
  right_inv _ := rfl

theorem supplied (h : hasOut n P S a (zeroVertex (n a)) = true) :
    Public n P S a (eventOf n P S a (zeroVertex (n a))) := by
  rw [public_eventOf]
  simp [Endpoint, h]

theorem other_iff (h : hasOut n P S a (zeroVertex (n a)) = true) (u : List Bool) :
    (Endpoint n P S a u ∧ u ≠ zeroVertex (n a)) ↔ endOfLineRel n P S a u := by
  by_cases hu : u = zeroVertex (n a)
  · subst u
    simp [endOfLineRel, h]
  · cases hi : hasIn n P S a u <;> cases ho : hasOut n P S a u <;>
      simp [endOfLineRel, Endpoint, hu, hi, ho]

theorem decode_other (h : hasOut n P S a (zeroVertex (n a)) = true) (e : Event)
    (he : Public n P S a e) (hne : e ≠ eventOf n P S a (zeroVertex (n a))) :
    endOfLineRel n P S a e.key.2 := by
  obtain ⟨hp,hc⟩ := (public_iff n P S a e).mp he
  exact (other_iff n P S a h _).mp ⟨hp, fun k => hne (hc.trans (congrArg (eventOf n P S a) k))⟩

def clausePass (flag color other idx : Bool) : Prop :=
  flag = true ∨ color ≠ idx ∨ other = idx

theorem clause_difference (flag color other idx : Bool) :
    ((idx = true → clausePass flag color other false) ∧ ¬ clausePass flag color other idx) ↔
      color = idx ∧ other = (!idx) ∧ flag = false := by
  unfold clausePass
  cases flag <;> cases color <;> cases other <;> cases idx <;> decide

theorem write_difference (guard : Prop) (f y : Bool) :
    (¬ ((guard ∧ y = false) ↔ (guard ∧ y = f))) ↔ (guard ∧ f = true) := by
  by_cases h : guard <;> cases f <;> cases y <;> simp [h]

end SmithOdd.Logic

namespace SmithOdd.Logic
open Cslib.Complexity SmithOdd.Source Turing.MultiTapeTM

theorem middleCircuit (a : Input) (v w : Key) :
    Forward Prod.fst predCode succCode a v w ↔ Backward Prod.fst predCode succCode a v w :=
  middle _ _ _ a (fun _ _ => length_evalCircuitCode _ _ _)
    (fun _ _ => length_evalCircuitCode _ _ _) v w

/-- Test the actual two clauses, including the preceding test if this is the second one. -/
def TestChange (a : Known) (e : Event) : Prop :=
  let flag := if e.source then incoming Prod.fst predCode succCode a.val e.key
              else outgoing Prod.fst predCode succCode a.val e.key
  live Prod.fst predCode succCode a.val e.key ∧
    (e.clause = true → clausePass flag e.key.1 e.otherColor false) ∧
    ¬ clausePass flag e.key.1 e.otherColor e.clause

theorem testChange_iff (a : Known) (e : Event) :
    TestChange a e ↔ Public Prod.fst predCode succCode a.val e := by
  unfold TestChange Public
  dsimp only
  rw [clause_difference, eq_comm (a := e.key.1) (b := e.clause)]

def initial (a : Known) := eventOf Prod.fst predCode succCode a.val (zeroVertex a.val.1)

theorem initial_passes (a : Known) : TestChange a (initial a) :=
  (testChange_iff a _).mpr (supplied _ _ _ a.val a.property)

/-- Code a public change as four header bits and the original vertex name. -/
def pack (e : Event) : List Bool :=
  e.source :: e.key.1 :: e.clause :: e.otherColor :: e.key.2

def FindChange (a : Known) (w : List Bool) : Prop :=
  ∃ e, TestChange a e ∧ e ≠ initial a ∧ w = pack e

theorem change_witness (a : Known) {u : List Bool} (hu : OtherEndpoint a u) :
    FindChange a (pack (eventOf Prod.fst predCode succCode a.val u)) := by
  obtain ⟨h, hn⟩ := (other_iff Prod.fst predCode succCode a.val a.property u).mpr hu
  refine ⟨_, (testChange_iff a _).mpr ((public_eventOf _ _ _ _ u).mpr h), ?_, rfl⟩
  exact fun he => hn (congrArg (fun e : Event => e.key.2) he)

theorem change_sound (a : Known) {w : List Bool} (hw : FindChange a w) :
    OtherEndpoint a (w.drop 4) := by
  obtain ⟨e, hc, hn, rfl⟩ := hw
  exact decode_other Prod.fst predCode succCode a.val a.property e
    ((testChange_iff a e).mp hc) hn

theorem changes_reduction : SearchReducible encKnown encKnown OtherEndpoint FindChange := by
  refine ⟨id, fun p => p.2.drop 4, .id', ?_, ?_, fun a w h => change_sound a h⟩
  · fun_prop
  · intro a ha
    obtain ⟨u, hu⟩ := mem_searchDomain.mp ha
    exact mem_searchDomain.mpr ⟨_, change_witness a hu⟩

theorem changes_hard : SearchHard @PPAD encKnown FindChange :=
  otherEndpoint_hard.trans changes_reduction

end SmithOdd.Logic
