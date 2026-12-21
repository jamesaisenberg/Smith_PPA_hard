module
public import SmithOdd.SelectorBlock
public import SmithOdd.Child
public import SmithOdd.HubPass
public import SmithOdd.Relabel

/-! The full 38-contact selector as a schedule block. Failure of a
Boolean tour check is accompanied by a verified separating coloring. -/
@[expose] public section
namespace SmithOdd.SelectorBlock
open Network Pairing
open Pairing.Schedule

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def routes : Routes := (start,before,translate (2,3),after)

theorem good : Good routes := by
  have hs : Matches 38 start := matching_sound (by decide +kernel)
  obtain ⟨hl,hr,he,_⟩ := layout
  have hc : Matches 38 (step left (translate (2,3))) := by
    simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,left] using run_matches hs hl
  have ht : Matches 38 right := run_matches hs hr
  rw [legal_append,Bool.and_eq_true] at hl
  refine ⟨⟨hs.nodup,hs.mem.mpr (by decide)⟩,?_,(Bool.and_eq_true _ _).mp hl.2 |>.1,?_⟩
  · rintro (_|_)
    · exact hl.1
    · exact hr
  · intro i
    change partner i (step left (translate (2,3))) = partner i right
    by_cases hi : i < 38
    · exact beq_iff_eq.mp (List.all_eq_true.mp he i (List.mem_range.mpr hi))
    · rw [(absent (mt hc.mem.mp hi)).2,(absent (mt ht.mem.mp hi)).2]

/-- Search for a cut by following the component of zero. The checker
verifies the coloring directly, so no completeness of this search is used. -/
def disconnected (w d : Wiring) : Bool :=
  let seen := follow w d 0 38
  let f := fun i => seen.contains i
  (w ++ d).all (fun e => f e.1 == f e.2) && (List.range 38).any (fun i => f i != f 0)

theorem cut {w d : Wiring} (h : disconnected w d = true) : ¬Passes 38 w d := by
  let f := fun i => (follow w d 0 38).contains i
  have hh : Respects (w ++ d) f ∧ ∃ i < 38, f i ≠ f 0 := by
    simpa [f,disconnected,Respects,List.all_eq_true,List.any_eq_true,forall_and,or_imp] using h
  obtain ⟨hw,hd⟩ := respects_append.mp hh.1
  obtain ⟨i,hi,hne⟩ := hh.2
  exact fun hp => hne (hp f hw hd i hi)

theorem cuts (a t x y : Bool) :
    let d := data a t x y
    (old a y = false → disconnected left d = true) ∧
    (new a t x y = false → disconnected right d = true) ∧
    ((t && !x) = false → disconnected thirdRow d = true) := by
  cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel

def judge (a t x y : Bool) (w : Wiring) := Passes 38 w (data a t x y)

theorem outcomes (a t x y : Bool) :
    (judge a t x y left ↔ old a y = true) ∧
    (judge a t x y right ↔ new a t x y = true) ∧
    (judge a t x y thirdRow ↔ (t && !x) = true) := by
  obtain ⟨_,hl,hr,ht⟩ := centers a t x y
  obtain ⟨cl,cr,ct⟩ := cuts a t x y
  exact ⟨⟨fun hp => by_contra fun h => cut (cl (Bool.eq_false_iff.mpr h)) hp,
      fun h => oneCircuit_sound (hl.trans h)⟩,
    ⟨fun hp => by_contra fun h => cut (cr (Bool.eq_false_iff.mpr h)) hp,
      fun h => oneCircuit_sound (hr.trans h)⟩,
    ⟨fun hp => by_contra fun h => cut (ct (Bool.eq_false_iff.mpr h)) hp,
      fun h => oneCircuit_sound (ht.trans h)⟩⟩

theorem sound (a t x y : Bool) :
    Sound (fun _ => True) (fun _ => routes) (fun _ => judge a t x y) := by
  constructor
  · intro _ _ U V hu hv he
    unfold judge Passes
    apply forall_congr'; intro f
    rw [he.color_iff hu hv]
  · intro _ _
    apply oneCircuit_sound
    change test start a t x y = true
    cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel
  · rintro _ _ (_|_) hp k
    · have h := (prefixes a t x y).1 ((outcomes a t x y).1.mp hp)
      exact oneCircuit_sound (List.all_eq_true.mp h _ (state_mem start before k))
    · have h := (prefixes a t x y).2 ((outcomes a t x y).2.1.mp hp)
      exact oneCircuit_sound (List.all_eq_true.mp h _ (state_mem start after k))


variable {D : ℕ → Prop} {T : Table} {F : Judge} {q : Event}
    {P : Prop} {a t x y : Bool}

/-- Register the selector alongside any already verified family of blocks. -/
theorem extend {r : Routes} {J : Wiring → Prop}
    (ht : T (main q) = r) (hf : F (main q) = J)
    (h : Sound (fun _ => True) (fun _ => r) (fun _ => J))
    (hs : Sound (fun i => D i ∧ i ≠ main q) T F) : Sound D T F := by
  constructor
  · intro i hi
    by_cases he : i = main q
    · rw [he,hf]
      exact h.equiv 0 trivial
    · exact hs.equiv i ⟨hi,he⟩
  · intro i hi
    by_cases he : i = main q
    · rw [he,hf,ht]
      exact h.rest 0 trivial
    · exact hs.rest i ⟨hi,he⟩
  · intro i hi
    by_cases he : i = main q
    · rw [he,hf,ht]
      exact h.preserve 0 trivial
    · exact hs.preserve i ⟨hi,he⟩

/-- P includes every outside validity check and all untouched zeros.
No consistency premise is imposed on a,t,x,y. -/
structure Boundary (T : Table) (F : Judge) (q : Event) (P : Prop) (a t x y : Bool) : Prop where
  left : F (main q) (side (T (main q)) false) ↔ old a y = true
  right : F (main q) (side (T (main q)) true) ↔ new a t x y = true
  direction : rev q = false
  guard : listPass F T (guards q) ↔ P ∧ (a || !x) = true
  before : listPass F T (Schedule.old q) ↔ P ∧ old a y = true
  after : listPass F T (Schedule.new q) ↔ P ∧ ((a || !x) && new a t x y) = true

theorem Boundary.correct (h : Boundary T F q P a t x y) : Correct F T q := by
  constructor
  · rw [h.before,predicate,h.guard,h.direction,h.left]
    simp only [old,Bool.and_eq_true,Bool.or_eq_true]
    tauto
  · rw [h.after,predicate,h.guard,h.direction,Bool.not_false,h.right,Bool.and_eq_true,and_assoc]

theorem Boundary.delta (h : Boundary T F q P a t x y) :
    changed F T q ↔ P ∧ t = true ∧ x = false := by
  rw [changed,h.before,h.after]
  cases a <;> cases t <;> cases x <;> cases y <;> simp [new,old]

theorem Boundary.changes {n : ℕ} {B : Address} {W : Wiring} {H : Wiring → Prop}
    (h : Boundary T F q P a t x y)
    (hs : Sound D T F)
    (hc : Coherent D T q) (hr : Realizes n D B F H)
    (hw : Ready n D B (holds T (Schedule.old q)) W) (k : ℕ) :
    Changes H W (compile W (batch B (event T q))) k ↔
      k = (batch B (prefixJobs T q)).length+2 ∧ P ∧ t = true ∧ x = false := by
  rw [hr.event hs hc h.correct hw,h.delta]

end SmithOdd.SelectorBlock
