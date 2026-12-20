import SmithOdd.Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
Normalize Frontier's circuit EndOfLine to instances where zero is a known source.
The normalization covers all inputs, including width zero and arbitrary circuit codes.
-/

namespace SmithOdd.Source

open Cslib.Complexity Turing.MultiTapeTM

abbrev Input := ℕ × CircuitCode × CircuitCode

def predCode (p : Input × List Bool) : List Bool :=
  evalCircuitCode p.1.1 p.1.2.1 p.2

def succCode (p : Input × List Bool) : List Bool :=
  evalCircuitCode p.1.1 p.1.2.2 p.2

/-- The original circuit instance already has a distinguished source at zero. -/
def active (a : Input) : Bool :=
  hasOut Prod.fst predCode succCode a (zeroVertex a.1)

theorem zero_solves {a : Input} (h : active a = false) : EndOfLine a (zeroVertex a.1) :=
  endOfLineRel_zeroVertex_of_hasOut_eq_false
    (n := Prod.fst) (P := predCode) (S := succCode) (a := a) h

theorem active_poly : ComputableInPolyTime active encEndOfLine encBool := by
  have hn : ComputableInPolyTime (@Prod.fst ℕ (CircuitCode × CircuitCode))
      encEndOfLine encUnary := .fst _ _
  have hp : ComputableInPolyTime predCode (encProd encEndOfLine encBits) encBits := by
    unfold predCode
    fun_prop
  have hs : ComputableInPolyTime succCode (encProd encEndOfLine encBits) encBits := by
    unfold succCode
    fun_prop
  exact (computableInPolyTime_hasOut hn hp hs).comp
    (ComputableInPolyTime.id'.prod (computableInPolyTime_zeroVertex_comp hn))

abbrev Known := {a : Input // active a = true}

def encKnown : Known ↪ List Bool where
  toFun x := encEndOfLine x.val
  inj' := by
    intro x y h
    exact Subtype.ext (encEndOfLine.injective h)

def OtherEndpoint (a : Known) (u : List Bool) : Prop := EndOfLine a.val u

/-- A one-bit line from false to true, with a constant-zero predecessor. -/
def oneBit : Known :=
  ⟨(1, ([], []), ([(.const true, [])], [1])), by rfl⟩

theorem oneBit_solution : OtherEndpoint oneBit [true] := by
  exact ⟨rfl, rfl⟩

/-- For an already solved input we can output a fixed known-source instance. -/
def normalize (a : Input) : Known :=
  if h : active a = true then ⟨a, h⟩ else oneBit

def recover (x : Input × List Bool) : List Bool :=
  if active x.1 then x.2 else zeroVertex x.1.1

theorem normalize_poly : ComputableInPolyTime normalize encEndOfLine encKnown := by
  have h : ComputableInPolyTime (fun a => if active a then a else oneBit.val)
      encEndOfLine encEndOfLine :=
    .ite active_poly .id' (.const oneBit.val)
  refine h.of_enc_eq (fun a => ?_)
  cases ha : active a <;> simp [normalize, ha, encKnown]

theorem recover_poly :
    ComputableInPolyTime recover (encProd encEndOfLine encBits) encBits := by
  have fst := ComputableInPolyTime.fst encEndOfLine encBits
  have hn : ComputableInPolyTime (@Prod.fst ℕ (CircuitCode × CircuitCode))
      encEndOfLine encUnary := .fst _ _
  exact .ite (active_poly.comp fst) (.snd _ _)
    ((computableInPolyTime_zeroVertex_comp hn).comp fst)

theorem normalize_reduction :
    SearchReducible encEndOfLine encKnown EndOfLine OtherEndpoint := by
  refine ⟨normalize, recover, normalize_poly, recover_poly, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu⟩ := mem_searchDomain.mp ha
    apply mem_searchDomain.mpr
    cases h : active a with
    | false => exact ⟨[true], by simpa [normalize, h] using oneBit_solution⟩
    | true => exact ⟨u, by simpa [OtherEndpoint, normalize, h] using hu⟩
  · intro a w hw
    cases h : active a with
    | false => simpa [recover, h] using zero_solves h
    | true => simpa [OtherEndpoint, normalize, h, recover] using hw

/-- Consequently, the known-source formulation is PPAD-hard under Frontier's
ordinary polynomial-time reductions. -/
theorem otherEndpoint_hard : SearchHard @PPAD encKnown OtherEndpoint :=
  EndOfLine_searchComplete.2.trans normalize_reduction

theorem hardness_of_known
    (h : SearchReducible encKnown encSMITH OtherEndpoint SMITH_odd) : HardnessGoal :=
  otherEndpoint_hard.trans h

end SmithOdd.Source
