module

public import SmithOdd.LeafSource
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Formula.NodeCount
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.FinCases

/-!
Selected declarations from Mohammad Hajiaghayi's QuadraticChevalley-explorer.zip,
https://github.com/hajiaghayi/Chevalley/tree/2274d68e74eb26163e12b303d91985d1b653106c
UL/Def/def_3_0.lean (assignment, Leaf and encodings) and UL/Def/def_4_0.lean.
Only definitions are used. Replaced the umbrella imports by pinned SMITH
dependencies and MultiTapeTM.encPair by its current name encProd.
-/
@[expose] public section
set_option autoImplicit false

namespace UL

def assignmentToBits {N : ℕ} (z : Fin N → ZMod 2) : List Bool :=
  List.ofFn (fun i : Fin N => decide (z i = 1))

def bitsToAssignment (N : ℕ) (w : List Bool) : Fin N → ZMod 2 :=
  fun i => if w.getD i.val false then 1 else 0

def leafRawCand1 (s : ℕ) (circuit : Cslib.Complexity.CircuitCode) (u : List Bool) : List Bool :=
  (Cslib.Complexity.evalCircuitCode (2 * s) circuit u).take s

def leafRawCand2 (s : ℕ) (circuit : Cslib.Complexity.CircuitCode) (u : List Bool) : List Bool :=
  (Cslib.Complexity.evalCircuitCode (2 * s) circuit u).drop s

def leafRawNeighbors (s : ℕ) (circuit : Cslib.Complexity.CircuitCode)
    (u : List Bool) : List (List Bool) :=
  [leafRawCand1 s circuit u, leafRawCand2 s circuit u]

def leafNormalizedNeighbors (s : ℕ) (circuit : Cslib.Complexity.CircuitCode)
    (u : List Bool) : List (List Bool) :=
  (((leafRawNeighbors s circuit u).filter (fun v => decide (v ≠ u))).dedup).filter
    (fun v => decide (u ∈ leafRawNeighbors s circuit v))
def leafVertexDegree (s : ℕ) (circuit : Cslib.Complexity.CircuitCode) (u : List Bool) : ℕ :=
  (leafNormalizedNeighbors s circuit u).length

def IsLeafVertex (s : ℕ) (circuit : Cslib.Complexity.CircuitCode) (u : List Bool) : Prop :=
  u.length = s ∧ leafVertexDegree s circuit u = 1

def isLeafVertexBool (s : ℕ) (circuit : Cslib.Complexity.CircuitCode) (u : List Bool) : Bool :=
  decide (u.length = s ∧ leafVertexDegree s circuit u = 1)

structure LeafInstance where

  s : ℕ

  circuit : Cslib.Complexity.CircuitCode

  v0 : List Bool

  v0_isLeaf : IsLeafVertex s circuit v0

def LeafInstance.IsLeaf (inst : LeafInstance) (v : List Bool) : Prop :=
  IsLeafVertex inst.s inst.circuit v

def encZMod2 : ZMod 2 ↪ List Bool where
  toFun c := [decide (c = 1)]
  inj' c₁ c₂ h := by
    revert c₁ c₂
    decide

def encLeafInstance : LeafInstance ↪ List Bool where
  toFun inst :=
    Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Cslib.Circuits.Boolean.encCode Turing.MultiTapeTM.encBits)
      (inst.s, (inst.circuit, inst.v0))
  inj' a b h := by
    have hinj := (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Cslib.Circuits.Boolean.encCode
        Turing.MultiTapeTM.encBits)).injective h
    rcases a with ⟨sa, ca, v0a, ha⟩
    rcases b with ⟨sb, cb, v0b, hb⟩
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, rfl, rfl⟩ := hinj
    rfl

abbrev DeMorganOp : Type := Cslib.Circuits.Boolean.Op

abbrev deMorganSignature : Cslib.Circuits.Signature := Cslib.Circuits.Boolean.signature

abbrev deMorganBoolInterpretation : Cslib.Circuits.Interpretation deMorganSignature Bool :=
  Cslib.Circuits.Boolean.interpretation

def f2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

def boolToF2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

def deMorganF2Interpretation : Cslib.Circuits.Interpretation deMorganSignature (ZMod 2)
  | .const b, _ => boolToF2 b
  | .not, x => 1 + x 0
  | .and, x => x 0 * x 1
  | .or, x => 1 + (1 + x 0) * (1 + x 1)

abbrev BooleanCircuit (inputCount outputCount : ℕ) : Type :=
  Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature inputCount outputCount

def evalBooleanCircuit {inputCount outputCount : ℕ}
    (C : BooleanCircuit inputCount outputCount) (x : Fin inputCount → ZMod 2) :
    Fin outputCount → ZMod 2 :=
  C.eval deMorganF2Interpretation x

def evalBooleanCircuitBool {inputCount outputCount : ℕ}
    (C : BooleanCircuit inputCount outputCount) (x : Cslib.BitString inputCount) :
    Fin outputCount → Bool :=
  C.eval Cslib.Circuits.Boolean.interpretation x

def booleanCircuitSize {inputCount outputCount : ℕ}
    (C : BooleanCircuit inputCount outputCount) : ℕ :=
  C.size

abbrev BooleanFormula (n : ℕ) : Type :=
  Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n

abbrev CubePoint (n : ℕ) : Type := Fin n → ZMod 2

def cubeOrigin (n : ℕ) : CubePoint n := 0

def cubePointToBitString {n : ℕ} (t : CubePoint n) : Cslib.BitString n :=
  fun i => f2ToBool (t i)

def bitStringToCubePoint {n : ℕ} (x : Cslib.BitString n) : CubePoint n :=
  fun i => boolToF2 (x i)

def flipCubeCoord {n : ℕ} (t : CubePoint n) (i : Fin n) : CubePoint n :=
  Function.update t i (t i + 1)

def evalBooleanFormula {n : ℕ} (E : BooleanFormula n) (t : CubePoint n) : ZMod 2 :=
  E.eval deMorganF2Interpretation t

def evalBooleanFormulaBool {n : ℕ} (E : BooleanFormula n) (t : CubePoint n) : Bool :=
  E.eval Cslib.Circuits.Boolean.interpretation (cubePointToBitString t)

def booleanFormulaGateSize {n : ℕ} (E : BooleanFormula n) : ℕ :=
  E.size

def booleanFormulaLeafSize {n : ℕ} (E : BooleanFormula n) : ℕ :=
  E.leafSize

def booleanFormulaNodeCount {n : ℕ} (E : BooleanFormula n) : ℕ :=
  E.nodeCount

def booleanFormulaDoesNotUseCoord {n : ℕ} (E : BooleanFormula n) (i : Fin n) : Prop :=
  E.leafSizeIn {i} = 0

def booleanFormulaDoesNotUseCoordBool {n : ℕ} (E : BooleanFormula n) (i : Fin n) : Bool :=
  decide (E.leafSizeIn {i} = 0)

def booleanFormulaVanishesAtOrigin {n : ℕ} (E : BooleanFormula n) : Prop :=
  evalBooleanFormula E (cubeOrigin n) = 0

def booleanFormulaVanishesAtOriginBool {n : ℕ} (E : BooleanFormula n) : Bool :=
  decide (evalBooleanFormula E (cubeOrigin n) = 0)

def encodeBooleanFormulaTokens (n : ℕ) : BooleanFormula n → List (List Bool)
  | .input i => [false :: Turing.MultiTapeTM.encNat i.val]
  | .gate (.const b) _ => [[true, false, false, b]]
  | .gate .not args => [true, false, true] :: encodeBooleanFormulaTokens n (args 0)
  | .gate .and args =>
      [true, true, false] ::
        (encodeBooleanFormulaTokens n (args 0) ++ encodeBooleanFormulaTokens n (args 1))
  | .gate .or args =>
      [true, true, true] ::
        (encodeBooleanFormulaTokens n (args 0) ++ encodeBooleanFormulaTokens n (args 1))

def encodeBooleanFormula (n : ℕ) (F : BooleanFormula n) : List Bool :=
  Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits (encodeBooleanFormulaTokens n F)

def encBooleanFormula (n : ℕ) : BooleanFormula n ↪ List Bool where
  toFun := encodeBooleanFormula n
  inj' F₁ F₂ h := by
    have htok : encodeBooleanFormulaTokens n F₁ = encodeBooleanFormulaTokens n F₂ :=
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits).injective h
    suffices hpref :
        ∀ (A B : BooleanFormula n) (r₁ r₂ : List (List Bool)),
          encodeBooleanFormulaTokens n A ++ r₁ = encodeBooleanFormulaTokens n B ++ r₂ →
            A = B ∧ r₁ = r₂ by
      exact (hpref F₁ F₂ [] [] (by simpa using htok)).1
    intro A
    induction A with
    | input i₁ =>
      intro B r₁ r₂ hEq
      cases B with
      | input i₂ =>
        simp only [encodeBooleanFormulaTokens, List.singleton_append, List.cons.injEq,
          true_and] at hEq
        refine ⟨?_, hEq.2⟩
        exact congrArg Cslib.Circuits.Formula.input
          (Fin.ext (Turing.MultiTapeTM.encNat.injective hEq.1))
      | gate op₂ args₂ =>
        cases op₂ <;> simp [encodeBooleanFormulaTokens] at hEq
    | gate op₁ args₁ ih =>
      intro B r₁ r₂ hEq
      cases B with
      | input i₂ =>
        cases op₁ <;> simp [encodeBooleanFormulaTokens] at hEq
      | gate op₂ args₂ =>
        cases op₁ with
        | const b₁ =>
          cases op₂ with
          | const b₂ =>
            simp only [encodeBooleanFormulaTokens, List.singleton_append, List.cons.injEq,
              true_and, and_true] at hEq
            obtain ⟨hb, hr⟩ := hEq
            subst hb
            refine ⟨?_, hr⟩
            congr 1
            funext j
            exact Fin.elim0 j
          | not => simp [encodeBooleanFormulaTokens] at hEq
          | and => simp [encodeBooleanFormulaTokens] at hEq
          | or => simp [encodeBooleanFormulaTokens] at hEq
        | not =>
          cases op₂ with
          | const b₂ => simp [encodeBooleanFormulaTokens] at hEq
          | not =>
            simp only [encodeBooleanFormulaTokens, List.cons_append, List.cons.injEq,
              true_and] at hEq
            obtain ⟨h0, hr⟩ := ih 0 (args₂ 0) r₁ r₂ hEq
            refine ⟨?_, hr⟩
            congr 1
            funext j
            fin_cases j
            exact h0
          | and => simp [encodeBooleanFormulaTokens] at hEq
          | or => simp [encodeBooleanFormulaTokens] at hEq
        | and =>
          cases op₂ with
          | const b₂ => simp [encodeBooleanFormulaTokens] at hEq
          | not => simp [encodeBooleanFormulaTokens] at hEq
          | and =>
            simp only [encodeBooleanFormulaTokens, List.cons_append, List.append_assoc,
              List.cons.injEq, true_and] at hEq
            obtain ⟨h0, hrest⟩ :=
              ih 0 (args₂ 0) (encodeBooleanFormulaTokens n (args₁ 1) ++ r₁)
                (encodeBooleanFormulaTokens n (args₂ 1) ++ r₂) hEq
            obtain ⟨h1, hr⟩ := ih 1 (args₂ 1) r₁ r₂ hrest
            refine ⟨?_, hr⟩
            congr 1
            funext j
            fin_cases j
            · exact h0
            · exact h1
          | or => simp [encodeBooleanFormulaTokens] at hEq
        | or =>
          cases op₂ with
          | const b₂ => simp [encodeBooleanFormulaTokens] at hEq
          | not => simp [encodeBooleanFormulaTokens] at hEq
          | and => simp [encodeBooleanFormulaTokens] at hEq
          | or =>
            simp only [encodeBooleanFormulaTokens, List.cons_append, List.append_assoc,
              List.cons.injEq, true_and] at hEq
            obtain ⟨h0, hrest⟩ :=
              ih 0 (args₂ 0) (encodeBooleanFormulaTokens n (args₁ 1) ++ r₁)
                (encodeBooleanFormulaTokens n (args₂ 1) ++ r₂) hEq
            obtain ⟨h1, hr⟩ := ih 1 (args₂ 1) r₁ r₂ hrest
            refine ⟨?_, hr⟩
            congr 1
            funext j
            fin_cases j
            · exact h0
            · exact h1

abbrev CubeEventIndex (n : ℕ) : Type := Option (Fin n)

def CubeEventIndex.edgeDir {n : ℕ} (i : Fin n) : CubeEventIndex n :=
  some i

def CubeEventIndex.mark {n : ℕ} : CubeEventIndex n :=
  none

def CubeEventIndex.IsIncidentEdge {n : ℕ} (e : CubeEventIndex n) : Prop :=
  ∃ i : Fin n, e = some i

def CubeEventIndex.IsMark {n : ℕ} (e : CubeEventIndex n) : Prop :=
  e = none

def CubeEventIndex.orderedList (n : ℕ) : List (CubeEventIndex n) :=
  (List.finRange n).map some ++ [none]

def CubeEventOccurs {n : ℕ} (E : CubeEventIndex n → BooleanFormula n)
    (e : CubeEventIndex n) (t : CubePoint n) : Prop :=
  evalBooleanFormula (E e) t = 1

def cubeEventOccursBool {n : ℕ} (E : CubeEventIndex n → BooleanFormula n)
    (e : CubeEventIndex n) (t : CubePoint n) : Bool :=
  decide (evalBooleanFormula (E e) t = 1)

def IncidentEdgeOccursAt {n : ℕ} (E : CubeEventIndex n → BooleanFormula n)
    (i : Fin n) (t : CubePoint n) : Prop :=
  CubeEventOccurs E (some i) t

def MarkOccursAt {n : ℕ} (E : CubeEventIndex n → BooleanFormula n) (t : CubePoint n) : Prop :=
  CubeEventOccurs E none t

def markOccursAtBool {n : ℕ} (E : CubeEventIndex n → BooleanFormula n) (t : CubePoint n) : Bool :=
  cubeEventOccursBool E none t

def activeCubeEventsAt {n : ℕ} (E : CubeEventIndex n → BooleanFormula n)
    (t : CubePoint n) : Finset (CubeEventIndex n) :=
  Finset.univ.filter (fun e => evalBooleanFormula (E e) t = 1)

def MarkedCubePointBits {n : ℕ} (E : CubeEventIndex n → BooleanFormula n) (w : List Bool) : Prop :=
  w.length = n ∧ MarkOccursAt E (bitsToAssignment n w)

abbrev F22 : Type := Fin 2 → ZMod 2

def IsNonzeroColor (c : F22) : Prop :=
  c ≠ 0

def isNonzeroColorBool (c : F22) : Bool :=
  decide (c ≠ 0)

abbrev CubeColor : Type := {c : F22 // c ≠ 0}

def nonzeroColorsF22 : Finset F22 :=
  Finset.univ.filter (fun c : F22 => c ≠ 0)

def colorVec10 : F22 := ![1, 0]

def colorVec01 : F22 := ![0, 1]

def colorVec11 : F22 := ![1, 1]

def AreLinearlyIndependentColors (c₁ c₂ : F22) : Prop :=
  LinearIndependent (ZMod 2) ![c₁, c₂]

def ValidEventColoring {n : ℕ} (d : CubeEventIndex n → F22) : Prop :=
  ∀ e : CubeEventIndex n, IsNonzeroColor (d e)

def encF22 : F22 ↪ List Bool where
  toFun c := Turing.MultiTapeTM.encProd encZMod2 encZMod2 (c 0, c 1)
  inj' c₁ c₂ h := by
    have hinj := (Turing.MultiTapeTM.encProd encZMod2 encZMod2).injective h
    simp only [Prod.mk.injEq] at hinj
    funext i
    fin_cases i
    · exact hinj.1
    · exact hinj.2

structure ColoredCubeRepresentation where

  n : ℕ

  d : CubeEventIndex n → F22

  E : CubeEventIndex n → BooleanFormula n

def ColoredCubeRepresentation.dirColor (rep : ColoredCubeRepresentation) (i : Fin rep.n) : F22 :=
  rep.d (some i)

def ColoredCubeRepresentation.markColor (rep : ColoredCubeRepresentation) : F22 :=
  rep.d none

def ColoredCubeRepresentation.dirFormula (rep : ColoredCubeRepresentation)
    (i : Fin rep.n) : BooleanFormula rep.n :=
  rep.E (some i)

def ColoredCubeRepresentation.markFormula (rep : ColoredCubeRepresentation) :
    BooleanFormula rep.n :=
  rep.E none

def ColoredCubeRepresentation.HasValidColors (rep : ColoredCubeRepresentation) : Prop :=
  ValidEventColoring rep.d

def ColoredCubeRepresentation.EdgeFormulasIndependentOfOwnCoord
    (rep : ColoredCubeRepresentation) : Prop :=
  ∀ i : Fin rep.n, booleanFormulaDoesNotUseCoord (rep.dirFormula i) i

def ColoredCubeRepresentation.FormulasVanishAtOrigin (rep : ColoredCubeRepresentation) : Prop :=
  ∀ e : CubeEventIndex rep.n, booleanFormulaVanishesAtOrigin (rep.E e)

def ColoredCubeRepresentation.ZeroOrTwoDistinctColorEvents
    (rep : ColoredCubeRepresentation) : Prop :=
  ∀ t : CubePoint rep.n,
    (∀ e : CubeEventIndex rep.n, ¬CubeEventOccurs rep.E e t) ∨
    (∃ e₁ e₂ : CubeEventIndex rep.n,
      e₁ ≠ e₂ ∧ rep.d e₁ ≠ rep.d e₂ ∧
      ∀ e : CubeEventIndex rep.n, CubeEventOccurs rep.E e t ↔ (e = e₁ ∨ e = e₂))

def ColoredCubeRepresentation.IsWellFormed (rep : ColoredCubeRepresentation) : Prop :=
  2 ≤ rep.n ∧
  rep.HasValidColors ∧
  rep.EdgeFormulasIndependentOfOwnCoord ∧
  rep.FormulasVanishAtOrigin ∧
  rep.ZeroOrTwoDistinctColorEvents

def ColoredCubeRepresentation.IsMarkedPoint (rep : ColoredCubeRepresentation)
    (t : CubePoint rep.n) : Prop :=
  MarkOccursAt rep.E t

def ColoredCubeRepresentation.MarkedBitString (rep : ColoredCubeRepresentation)
    (w : List Bool) : Prop :=
  MarkedCubePointBits rep.E w

def encColoredCubeRepresentation : ColoredCubeRepresentation ↪ List Bool where
  toFun rep :=
    Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList encF22) encF22)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits))
      (rep.n,
        ((List.ofFn (fun i : Fin rep.n => rep.d (some i)), rep.d none),
         ((List.ofFn (fun i : Fin rep.n => encBooleanFormula rep.n (rep.E (some i)))),
          encBooleanFormula rep.n (rep.E none))))
  inj' a b h := by
    have hinj := (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList encF22) encF22)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits))).injective h
    rcases a with ⟨na, da, Ea⟩
    rcases b with ⟨nb, db, Eb⟩
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, ⟨hdDir, hdMark⟩, ⟨hEDir, hEMark⟩⟩ := hinj
    have hdFn := List.ofFn_injective hdDir
    have hEFn := List.ofFn_injective hEDir
    have hdEq : da = db := by
      funext e
      cases e with
      | none => exact hdMark
      | some i => exact congrFun hdFn i
    have hEEq : Ea = Eb := by
      funext e
      cases e with
      | none => exact (encBooleanFormula na).injective hEMark
      | some i => exact (encBooleanFormula na).injective (congrFun hEFn i)
    subst hdEq hEEq
    rfl

end UL
