import Completeness

/-! The four-vertex example from Section 8 of the statement guide. -/
namespace StatementGuide.FourVertices
open Cslib.Complexity SmithOdd SmithOdd.Rotate

def complete : Graph := ⟨[0,1,2,3], [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]⟩

def input : Instance := by
  refine ⟨(complete,[0,1,2,3]), ?_, ?_⟩
  · rintro ⟨v,hv⟩
    change Odd (complete.induced.degree ⟨v,hv⟩)
    rw [← Hub.neighborhood_degree complete hv]
    simp only [complete, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨1, by decide⟩
  · change IsTour complete [0,1,2,3]
    refine ⟨by decide, fun v => Iff.rfl, by decide, ?_⟩
    exact (Graph.cycleChainBool_eq_true_iff (Graph.adjBool_eq_true_iff complete)).mp (by decide)

def zeroName := zeroVertex 21
def otherName := [true] ++
  [false,false,false,false] ++ [true,false,false,false] ++
  [true,true,true,false] ++ [true,true,false,false] ++
  [true,false,false,false]

example : origin input = ([0,1,2,3],1) := by decide
example : width input = 21 := by decide
example : name input (origin input) = zeroName := by decide
example : read input otherName = ([0,1,3,2],1) := by decide
example : A (input,zeroName) = otherName := by decide
example : A (input,otherName) = zeroName := by decide
example : B (input,zeroName) = zeroName := by decide
example : B (input,otherName) = otherName := by decide
example : guard input (raw input (origin input)) = false := by decide
example : Another input [0,1,3,2] := by
  have hw : leafRel width A B input otherName := by
    unfold leafRel
    exact ⟨by decide, by decide⟩
  have h := Rotate.answer hw
  have hd : (read input otherName).1 = [0,1,3,2] := by decide
  rw [hd] at h
  exact h
end StatementGuide.FourVertices
