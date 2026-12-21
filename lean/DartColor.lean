/-!
Local lemmas for the SMITH incidence construction.
The input pair of bits is (descending, rank). A recolored dart has both
bits true. Its reversal ascends and the other dart at its tail has rank zero.
The only further information it needs is one bit from each of these darts.
-/

namespace SmithOdd.Dart

/-- The arguments after 'rank' give the rank of the reverse dart and
the direction of the other dart from this tail, when needed. -/
def color (down rank rev otherDown : Bool) : Fin 3 :=
  if rank && (!down || !rev) then 1
  else if down && (!rank || (rev && !otherDown)) then 2
  else 0

theorem opposite (down rank rev otherDown otherDown' : Bool) :
    color down rank rev otherDown ≠ color (!down) rev rank otherDown' := by
  cases down <;> cases rank <;> cases rev <;> cases otherDown <;> cases otherDown' <;> decide

theorem tail (firstDown secondDown rev₀ rev₁ : Bool) :
    color firstDown false rev₀ secondDown ≠ color secondDown true rev₁ firstDown := by
  cases firstDown <;> cases secondDown <;> cases rev₀ <;> cases rev₁ <;> decide

theorem leaf (down rev unused : Bool) : color down false rev unused ≠ 1 := by
  cases down <;> cases rev <;> cases unused <;> decide

def allowed (i j : Fin 3) (x y : Bool) : Bool :=
  let a := (i == 1 || j == 1)
  let t := (i == 2 || j == 2)
  (a && !y) ^^ (t && !x)

def codes (k : Fin 3) (x y : Bool) : Bool :=
  (x == (k == 1)) && (y == (k == 2))

theorem selects : ∀ (i j : Fin 3) (x y : Bool), i ≠ j →
    allowed i j x y = (codes i x y || codes j x y) := by decide

theorem veto : ∀ (i : Fin 3) (x y : Bool), i ≠ 1 →
    (allowed i 1 x y && !x) = codes i x y ∧
    (allowed i 1 x y && x) = (x && !y) := by decide

end SmithOdd.Dart

#print axioms SmithOdd.Dart.opposite
#print axioms SmithOdd.Dart.tail
#print axioms SmithOdd.Dart.selects
#print axioms SmithOdd.Dart.veto
