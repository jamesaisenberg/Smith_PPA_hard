import SmithOdd.ChevalleyDefs

/- UL/Stmt/lem_4_1.lean at the revision recorded in ChevalleyDefs.lean.
Only imports and the renaming of MultiTapeTM.encPair to encProd have changed. -/
set_option autoImplicit false

namespace UL

/-- Lemma 4.1 (Colored cube representation, paper p.6).
Exactly the paper's statement, as a Prop. -/
def S_lem_4_1 : Prop :=
  ∃ (construct : LeafInstance → ColoredCubeRepresentation)
    (encodeLeaf : LeafInstance × List Bool → List Bool)
    (decodeMarked : LeafInstance × List Bool → List Bool),
    Turing.MultiTapeTM.ComputableInPolyTime construct
      encLeafInstance encColoredCubeRepresentation ∧
    (∃ sizeBound : ℕ → ℕ,
      Cslib.PolynomiallyBounded sizeBound ∧
      ∀ (inst : LeafInstance) (e : CubeEventIndex (construct inst).n),
        booleanFormulaNodeCount ((construct inst).E e) ≤
          sizeBound (encLeafInstance inst).length) ∧
    Turing.MultiTapeTM.ComputableInPolyTime encodeLeaf
      (Turing.MultiTapeTM.encProd encLeafInstance Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits ∧
    Turing.MultiTapeTM.ComputableInPolyTime decodeMarked
      (Turing.MultiTapeTM.encProd encLeafInstance Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits ∧
    ∀ inst : LeafInstance,
      let rep := construct inst
      let leafToMarkedPoint (v : List Bool) : CubePoint rep.n :=
        bitsToAssignment rep.n (encodeLeaf (inst, v))
      let markedPointToLeaf (t : CubePoint rep.n) : List Bool :=
        decodeMarked (inst, assignmentToBits t)
      2 ≤ rep.n ∧
      rep.HasValidColors ∧
      rep.EdgeFormulasIndependentOfOwnCoord ∧
      rep.FormulasVanishAtOrigin ∧
      rep.ZeroOrTwoDistinctColorEvents ∧
      (∀ v : List Bool, inst.IsLeaf v → rep.MarkedBitString (encodeLeaf (inst, v))) ∧
      (∀ w : List Bool, rep.MarkedBitString w → inst.IsLeaf (decodeMarked (inst, w))) ∧
      (∀ v : List Bool, inst.IsLeaf v → decodeMarked (inst, encodeLeaf (inst, v)) = v) ∧
      (∀ w : List Bool, rep.MarkedBitString w → encodeLeaf (inst, decodeMarked (inst, w)) = w) ∧
      (∀ v : List Bool,
        inst.IsLeaf v →
          rep.IsMarkedPoint (leafToMarkedPoint v) ∧
          markedPointToLeaf (leafToMarkedPoint v) = v) ∧
      (∀ t : CubePoint rep.n,
        rep.IsMarkedPoint t →
          inst.IsLeaf (markedPointToLeaf t) ∧
          leafToMarkedPoint (markedPointToLeaf t) = t)

end UL
