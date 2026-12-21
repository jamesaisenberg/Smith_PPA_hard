import Routes

/-! The local factorization in Section 6. Joining three contacts of each
input gives a six-contact signal again, with value a AND (NOT b). -/
namespace SmithOdd.Fast
open Pairing Network

def fixed : Wiring := [(1,10),(2,11),(6,7)]
def pairInputs (a b : Bool) : Wiring := signal 1 a ++ signal 7 b ++ fixed
def outputName (i : ℕ) := [3,4,5,8,9,12][i]?.getD 0
def outputSignal (b : Bool) := Tape.rename outputName (signal 0 b)

private theorem empty (g : Color ℕ) : Respects [] g := by simp [Respects]

/-- Every color constant on the two given signals and three wires is
determined by the six free ends. Conversely, the induced matching on
those ends is exactly the output signal. -/
theorem product_gate (a b : Bool) (g : Color ℕ) :
    Respects (pairInputs a b) g ↔
      Respects (outputSignal (a && !b)) g ∧
      g 1 = g (if a then 4 else if b then 8 else 9) ∧
      g 2 = g (if a then 5 else if b then 8 else 12) ∧
      g 6 = g (if a then 3 else 5) ∧ g 7 = g 6 ∧ g 10 = g 1 ∧ g 11 = g 2 := by
  cases a <;> cases b <;>
    simp only [pairInputs,outputSignal,signal,fixed,Bool.not_true,Bool.not_false,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,List.cons_append,
      List.nil_append,Tape.rename,List.map_cons,List.map_nil,outputName,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,respects_cons,empty,and_true] <;> grind

/-- Translate the same three wires by 12 for the second product. -/
def common : Wiring :=
  fixed ++ Tape.rename (12+·) fixed ++
    [(8,21),(9,17),(12,15),(16,20),(24,25)]

theorem two_copies :
    same 26 left ([(0,3),(4,5)] ++ common) = true ∧
    same 26 right ([(0,4),(3,5)] ++ common) = true ∧
    same 26 thirdRow ([(0,5),(3,4)] ++ common) = true := by decide +kernel

/-- After contracting the return path 24--0, only these twelve contacts
are needed for the last four-case check. Relabel the free ends in order. -/
def combine (F G : Bool) :=
  signal 0 F ++ signal 6 G

def rest : Wiring := [(3,10),(4,8),(5,6),(7,9)]
def finish (m : Wiring) := m ++ rest

theorem product_table (F G : Bool) :
    let D := combine F G
    let A := finish [(11,0),(1,2)]
    let B := finish [(11,1),(0,2)]
    let C := finish [(11,2),(0,1)]
    isMatching 12 D = true ∧ isMatching 12 A = true ∧ isMatching 12 B = true ∧
      isMatching 12 C = true ∧ oneCircuit 12 A D = G ∧
      oneCircuit 12 B D = (G ^^ F) ∧ oneCircuit 12 C D = F := by
  cases F <;> cases G <;> decide +kernel

end SmithOdd.Fast
#print axioms SmithOdd.Fast.product_gate
#print axioms SmithOdd.Fast.two_copies
#print axioms SmithOdd.Fast.product_table
