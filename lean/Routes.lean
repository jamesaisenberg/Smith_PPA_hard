import SmithOdd.SelectorSchedule
import SmithOdd.SelectorInterval

/-! Shorter routes to a selector with consecutive reads. Each of the four
arguments has exactly one signal.
Adapted from SmithOdd.SelectorBlock and SmithOdd.SelectorSchedule. -/
namespace SmithOdd.Fast
open Network Pairing Pairing.Schedule
open SelectorBlock (old new)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def start : Wiring := (List.range 13).map fun i => (2*i,2*i+1)
def data (a t x y : Bool) : Wiring :=
  [(0,25)] ++ signal 1 t ++ signal 7 x ++ signal 13 a ++ signal 19 y
def test (w : Wiring) (a t x y : Bool) := oneCircuit 26 w (data a t x y)
def judge (a t x y : Bool) (w : Wiring) := Passes 26 w (data a t x y)
def intact (w : Wiring) :=
  partner 24 w == 25

def prep : Wiring :=
  [(8,9),(12,13),(14,15),(22,23),(8,13),(20,21),(2,3),(10,11),(9,1)]
def before : Wiring := prep ++ [(16,17),(3,20)]
def after : Wiring := prep ++ [(4,5),(16,17),(5,9),(20,3),(9,16),(4,17)]
def left := before.foldl step start
def right := after.foldl step start
def thirdRow := step left (5,4)

theorem layout :
    legalWord start (before ++ [(4,5)]) = true ∧
    legalWord start after = true ∧
    same 26 (step left ((4,5))) right = true ∧
    ((history start before ++ history start after) ++ [thirdRow]).all
       (fun w => isMatching 26 w && intact w) = true := by decide +kernel

def disconnected (w d : Wiring) : Bool :=
  let seen := follow w d 0 26
  let f := fun i => seen.contains i
  (w ++ d).all (fun e => f e.1 == f e.2) && (List.range 26).any (fun i => f i != f 0)

theorem cut {w d : Wiring} (h : disconnected w d = true) : ¬Passes 26 w d := by
  let f := fun i => (follow w d 0 26).contains i
  have hh : Respects (w ++ d) f ∧ ∃ i < 26, f i ≠ f 0 := by
    simpa [f,disconnected,Respects,List.all_eq_true,List.any_eq_true,forall_and,or_imp] using h
  obtain ⟨hw,hd⟩ := respects_append.mp hh.1
  obtain ⟨i,hi,hne⟩ := hh.2
  exact fun hp => hne (hp f hw hd i hi)

theorem centers (a t x y : Bool) :
    isMatching 26 (data a t x y) = true ∧
    test left a t x y = old a y ∧
    test right a t x y = new a t x y ∧
    test thirdRow a t x y = (t && !x) := by
  cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel

theorem prefixes (a t x y : Bool) :
    (old a y = true → (history start before).all (fun w => test w a t x y) = true) ∧
    (new a t x y = true → (history start after).all (fun w => test w a t x y) = true) := by
  cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel

def routes : Routes := (start,before,(4,5),after)

theorem good : Good routes := by
  have hs : Matches 26 start := matching_sound (by decide +kernel)
  obtain ⟨hl,hr,he,_⟩ := layout
  have hc : Matches 26 (step left ((4,5))) := by
    simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,left] using run_matches hs hl
  have ht : Matches 26 right := run_matches hs hr
  rw [legal_append,Bool.and_eq_true] at hl
  refine ⟨⟨hs.nodup,hs.mem.mpr (by decide)⟩,?_,(Bool.and_eq_true _ _).mp hl.2 |>.1,?_⟩
  · rintro (_|_)
    · exact hl.1
    · exact hr
  · intro i
    change partner i (step left ((4,5))) = partner i right
    by_cases hi : i < 26
    · exact beq_iff_eq.mp (List.all_eq_true.mp he i (List.mem_range.mpr hi))
    · rw [(absent (mt hc.mem.mp hi)).2,(absent (mt ht.mem.mp hi)).2]

theorem cuts (a t x y : Bool) :
    let d := data a t x y
    (old a y = false → disconnected left d = true) ∧
    (new a t x y = false → disconnected right d = true) ∧
    ((t && !x) = false → disconnected thirdRow d = true) := by
  cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel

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


theorem initial_matches : Matches 26 start := matching_sound (by decide +kernel)

open SelectorBlock.Interval Tape in
theorem passes {p : ℕ} {w : Wiring} (hp : 1 < p) (hw : Matches 26 w) (a t x y : Bool) :
    through p (p+26) (rename (far p 26) (data a t x y)) (rename (shift p) w) ↔
    judge a t x y w :=
  through_iff hw (matching_sound (centers a t x y).1) (by decide) hp

end SmithOdd.Fast
#print axioms SmithOdd.Fast.good
#print axioms SmithOdd.Fast.sound
