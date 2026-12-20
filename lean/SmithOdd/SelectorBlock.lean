module
public import SmithOdd.SelectorWriter

/-! Check the complete local selector block before formula suppression.
Actual contacts for F and V, the visit to the right operand, the
extra A signal and both final spacers all appear in the same matching.
This uses the passive signals supplied to the root. -/
@[expose] public section
namespace SmithOdd.SelectorBlock
open Pairing

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def start : Wiring := (List.range 19).map fun i => (2*i,2*i+1)

def data (a t x y : Bool) : Wiring :=
  [(0,37),(13,14),(27,28),(35,36)] ++ signal 1 t ++ signal 7 x ++
    signal 15 a ++ signal 21 y ++ signal 29 a

/-- F = T and not x, V = not (A and not y). Negative literals
use order 1,4,5,2,3,6 in their respective groups. -/
def prep : Wiring :=
  [(2,3),(10,11),(3,1), (28,29),(15,14),
   (16,17),(24,25),(17,15), (28,14),(3,29)]

def site (i : ℕ) := [0,3,4,5,8,9,14,17,22,23,18,19,28,29][i]?.getD 0
def translate (e : Wire) := (site e.1,site e.2)
def before : Wiring := prep ++ routeB.map translate
def after : Wiring := prep ++ routeA.map translate
def left : Wiring := before.foldl step start
def right : Wiring := after.foldl step start
def thirdRow := step left (translate (3,2))
def intact (w : Wiring) :=
  partner 30 w == 31 && partner 32 w == 33 && partner 34 w == 35 && partner 36 w == 37

theorem layout :
    legalWord start (before ++ [translate (2,3)]) = true ∧
    legalWord start after = true ∧
    same 38 (step left (translate (2,3))) right = true ∧
    ((history start before ++ history start after) ++ [thirdRow]).all
       (fun w => isMatching 38 w && intact w) = true := by decide +kernel

def test (w : Wiring) (a t x y : Bool) : Bool := oneCircuit 38 w (data a t x y)

/-- Old and new predicate values under the temporary guard. -/
def old (a y : Bool) := a && !y
def new (a t x y : Bool) := old a y ^^ (t && !x)

theorem centers (a t x y : Bool) :
    isMatching 38 (data a t x y) = true ∧
    test left a t x y = old a y ∧
    test right a t x y = new a t x y ∧
    test thirdRow a t x y = (t && !x) := by
  cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel

theorem prefixes (a t x y : Bool) :
    (old a y = true → (history start before).all (fun w => test w a t x y) = true) ∧
    (new a t x y = true → (history start after).all (fun w => test w a t x y) = true) := by
  cases a <;> cases t <;> cases x <;> cases y <;> decide +kernel

/-- While a boundary holds the old (respectively new) predicate,
installing (respectively removing) the local block cannot change it.
The Boolean g includes the guard and every outside validity check. -/
theorem protected_rows (g a t x y : Bool) :
    (∀ w ∈ history start before,
      ((g && old a y) && test w a t x y) = (g && old a y)) ∧
    (∀ w ∈ history start after,
      ((g && new a t x y) && test w a t x y) = (g && new a t x y)) ∧
    ((g && test left a t x y) ^^ (g && test right a t x y)) =
      (g && test thirdRow a t x y) := by
  obtain ⟨h₁,h₂⟩ := prefixes a t x y
  obtain ⟨_,hl,hr,ht⟩ := centers a t x y
  refine ⟨?_,?_,?_⟩
  · intro w hw
    by_cases h : old a y = true
    · simp [(List.all_eq_true.mp (h₁ h)) w hw]
    · simp [Bool.eq_false_iff.mpr h]
  · intro w hw
    by_cases h : new a t x y = true
    · simp [(List.all_eq_true.mp (h₂ h)) w hw]
    · simp [Bool.eq_false_iff.mpr h]
  · rw [hl,hr,ht]
    cases g <;> cases a <;> cases t <;> cases x <;> cases y <;> rfl

end SmithOdd.SelectorBlock
