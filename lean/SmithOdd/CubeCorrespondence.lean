import SmithOdd.ChevalleyStatement
import SmithOdd.CubeCompile

/-! An alternative proof of the colored-cube lemma, using the SMITH schedule.
No proof of the lemma from QuadraticChevalley is imported. -/
namespace SmithOdd.CubeFormula
open UL Undirected Undirected.Book ColoredBook Turing.MultiTapeTM

namespace Loader
variable (M : Books) (L : Loader) (C : Trace M) (a : LeafInstance)

/-- Evaluate any event of the output on any input point. The equivalence
also covers illegal clock states and the tag direction. -/
theorem events (e : CubeEventIndex (L.cube M a).n) (t : CubePoint (L.cube M a).n) :
    CubeEventOccurs (L.cube M a).E e t ↔
      ColoredCube.occurs (schedule M (L.adapt a)) ((eventIndex _).symm e) (toPoint t) :=
  CubeFormula.occurs_iff (boundaries M (L.adapt a)) e t

/-- All leaves and all marked bit strings, using the paper's types. -/
def leafEquiv :
    {v // a.IsLeaf v} ≃ {w // (L.cube M a).MarkedBitString w} where
  toFun v := ⟨L.forward M C (a,v.val),(L.forward_ok M C a v.val v.property).1⟩
  invFun w := ⟨L.inverse M (a,w.val),(L.inverse_ok M C a w.val w.property).1⟩
  left_inv v := Subtype.ext (L.forward_ok M C a v.val v.property).2
  right_inv w := Subtype.ext (L.inverse_ok M C a w.val w.property).2

theorem other_leaf_iff (w : List Bool) (hw : (L.cube M a).MarkedBitString w) :
    L.inverse M (a,w) ≠ a.v0 ↔ w ≠ L.forward M C (a,a.v0) := by
  have hv := (L.forward_ok M C a a.v0 a.v0_isLeaf).2
  have hr := (L.inverse_ok M C a w hw).2
  constructor
  · rintro hn rfl
    exact hn hv
  · intro hn h
    rw [h] at hr
    exact hn hr.symm

end Loader

theorem colored_cube_correspondence : UL.S_lem_4_1 := by
  obtain ⟨L⟩ := loader
  obtain ⟨M⟩ := Book.uniform
  obtain ⟨C⟩ := Book.trace_uniform M
  refine ⟨L.cube M,L.forward M C,L.inverse M,(construct_poly M).comp L.adapt_poly,
    L.size M,L.forward_poly M C,L.inverse_poly M,?_⟩
  intro a
  obtain ⟨hn,hc,hi,ho,he⟩ := construct_ok M (L.adapt a)
  refine ⟨hn,hc,hi,ho,he,fun v hv => (L.forward_ok M C a v hv).1,
    fun w hw => (L.inverse_ok M C a w hw).1, fun v hv => (L.forward_ok M C a v hv).2,
    fun w hw => (L.inverse_ok M C a w hw).2,?_,?_⟩
  · intro v hv
    obtain ⟨⟨hlen,hm⟩,hr⟩ := L.forward_ok M C a v hv
    refine ⟨hm,?_⟩
    dsimp only
    rw [assignment_roundtrip hlen]
    exact hr
  · intro t ht
    have hw : (L.cube M a).MarkedBitString (assignmentToBits t) := by
      refine ⟨by simp [assignmentToBits],?_⟩
      rw [bits_roundtrip]
      exact ht
    obtain ⟨hl,hr⟩ := L.inverse_ok M C a _ hw
    refine ⟨hl,?_⟩
    dsimp only
    rw [hr,bits_roundtrip]

end SmithOdd.CubeFormula
