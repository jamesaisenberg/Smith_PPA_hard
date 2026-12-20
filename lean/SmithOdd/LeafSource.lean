module

public import SmithOdd.Problem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
The source for the undirected construction. The directed variant `HardnessGoal`
concerns PPAD. Here `PPAHardnessGoal` uses PPA and exactly the same
encoding and SMITH relation. The normalization is a search reduction on
every Frontier circuit input, including malformed codes and width zero.
-/
@[expose] public section

namespace SmithOdd
open Cslib.Complexity Turing.MultiTapeTM

def PPAHardnessGoal : Prop := SearchHard @PPA encSMITH SMITH_odd

theorem ppaHardness_iff_leaf_reduces :
    PPAHardnessGoal ↔ SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  ⟨fun h => h encLeaf Leaf Leaf_searchComplete.1, Leaf_searchComplete.2.trans⟩

namespace Undirected

abbrev Input := ℕ × CircuitCode × CircuitCode
abbrev Name := List Bool

def fstN (z : Input × Name) : Name := evalCircuitCode z.1.1 z.1.2.1 z.2
def sndN (z : Input × Name) : Name := evalCircuitCode z.1.1 z.1.2.2 z.2
abbrev adj := undirectedEdge fstN sndN
abbrev oddAt := hasOddDegree fstN sndN

def known (a : Input) : Bool := oddAt a (zeroVertex a.1)

theorem known_poly : ComputableInPolyTime known encLeaf encBool := by
  have hn : ComputableInPolyTime (@Prod.fst ℕ (CircuitCode × CircuitCode))
      encLeaf encUnary := .fst _ _
  have h1 : ComputableInPolyTime fstN (encProd encLeaf encBits) encBits := by
    unfold fstN
    fun_prop
  have h2 : ComputableInPolyTime sndN (encProd encLeaf encBits) encBits := by
    unfold sndN
    fun_prop
  exact (computableInPolyTime_hasOddDegree h1 h2).comp
    (ComputableInPolyTime.id'.prod (computableInPolyTime_zeroVertex_comp hn))

abbrev Known := {a : Input // known a = true}

def encKnown : Known ↪ List Bool where
  toFun a := encLeaf a.val
  inj' := by
    intro x y h
    exact Subtype.ext (encLeaf.injective h)

def Other (a : Known) (u : Name) : Prop := Leaf a.val u

theorem other_iff (a : Known) (u : Name) :
    Other a u ↔ u.length = a.val.1 ∧ oddAt a.val u = true ∧ u ≠ zeroVertex a.val.1 := by
  change leafRel Prod.fst fstN sndN a.val u ↔ _
  by_cases h : u = zeroVertex a.val.1
  · have hx : oddAt a.val (zeroVertex a.val.1) = true := a.property
    simp [leafRel, h, hx, oddAt] at *
  · simp [leafRel, h, oddAt]

theorem zero_solves {a : Input} (ha : known a = false) : Leaf a (zeroVertex a.1) := by
  change leafRel Prod.fst fstN sndN a (zeroVertex a.1)
  unfold known oddAt at ha
  simp [leafRel, ha, length_zeroVertex]

/-- In the already-solved branch, use the edge between the two one-bit names. -/
def edgeInstance : Known :=
  ⟨(1, ([], []), ([(.const true, [])], [1])), by rfl⟩

theorem edge_solution : Other edgeInstance [true] := ⟨rfl, rfl⟩

def normalize (a : Input) : Known :=
  if h : known a = true then ⟨a,h⟩ else edgeInstance

def recover (x : Input × Name) : Name :=
  if known x.1 then x.2 else zeroVertex x.1.1

theorem normalize_poly : ComputableInPolyTime normalize encLeaf encKnown := by
  have h : ComputableInPolyTime (fun a => if known a then a else edgeInstance.val)
      encLeaf encLeaf :=
    .ite known_poly .id' (.const edgeInstance.val)
  refine h.of_enc_eq (fun a => ?_)
  cases ha : known a <;> simp [normalize, ha, encKnown]

theorem recover_poly : ComputableInPolyTime recover (encProd encLeaf encBits) encBits := by
  have fst := ComputableInPolyTime.fst encLeaf encBits
  have hn : ComputableInPolyTime (@Prod.fst ℕ (CircuitCode × CircuitCode))
      encLeaf encUnary := .fst _ _
  exact .ite (known_poly.comp fst) (.snd _ _)
    ((computableInPolyTime_zeroVertex_comp hn).comp fst)

theorem normalize_reduction : SearchReducible encLeaf encKnown Leaf Other := by
  refine ⟨normalize, recover, normalize_poly, recover_poly, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu⟩ := mem_searchDomain.mp ha
    apply mem_searchDomain.mpr
    cases h : known a with
    | false => exact ⟨[true], by simpa [normalize, h] using edge_solution⟩
    | true => exact ⟨u, by simpa [Other, normalize, h] using hu⟩
  · intro a w hw
    cases h : known a with
    | false => simpa [recover, h] using zero_solves h
    | true => simpa [Other, normalize, h, recover] using hw

theorem other_hard : SearchHard @PPA encKnown Other :=
  Leaf_searchComplete.2.trans normalize_reduction

end Undirected
end SmithOdd
