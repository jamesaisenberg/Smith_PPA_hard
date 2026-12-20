import SmithOdd.CubeLeaf

/-! Agreement on word order and on both directions of the bijection. -/
namespace SmithOdd.CubeFormula
open UL Undirected Undirected.Book ColoredCube ColoredBook Turing.MultiTapeTM

theorem ofFn_coords {β : Type} {b : ℕ} (f : Fin (dim b) → β) :
    List.ofFn f = f (index b none) ::
      (List.ofFn (fun i => f (index b (some (.inl i)))) ++
       List.ofFn (fun i => f (index b (some (.inr i))))) := by
  rw [List.ofFn_succ,List.ofFn_add]
  rfl

theorem order {b : ℕ} (t : CubePoint (dim b)) :
    assignmentToBits t = serialize (toPoint t) :=
  ofFn_coords (fun i => f2ToBool (t i))

@[simp] theorem bits_roundtrip {n : ℕ} (t : CubePoint n) :
    bitsToAssignment n (assignmentToBits t) = t := by
  funext i
  simp [bitsToAssignment,assignmentToBits,List.getD_eq_getElem?_getD,i.isLt]
  simpa [boolToF2,f2ToBool] using field_bit (t i)

theorem assignment_roundtrip {n : ℕ} {w : Name} (hw : w.length = n) :
    assignmentToBits (bitsToAssignment n w) = w := by
  subst n
  apply List.ext_getElem
  · simp [assignmentToBits]
  intro i _ hi
  simp [bitsToAssignment,assignmentToBits,List.getD_eq_getElem?_getD]

variable (M : Books) (z : Known)

theorem markedBits_iff (w : Name) :
    (construct M z).MarkedBitString w ↔ MarkedBits M z w := by
  change w.length = dim (width M z) ∧
    (rep (boundaries M z)).IsMarkedPoint (bitsToAssignment (dim (width M z)) w) ↔ _
  rw [marked_iff]
  constructor
  · rintro ⟨h,ho⟩
    exact ⟨_, ho, (order _).symm.trans (assignment_roundtrip h)⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨serialize_length p,?_⟩
    have e := order (ofPoint p)
    rw [to_of] at e
    rw [← e,bits_roundtrip,to_of]
    exact hp

namespace Loader
variable (L : Loader) (C : Trace M) (a : LeafInstance)

def cube := construct M (L.adapt a)
def forward (p : LeafInstance × Name) := encode M C (L.adapt p.1, relabel p.1 p.2)
def inverse (p : LeafInstance × Name) := relabel p.1 (decode M (L.adapt p.1,p.2))

theorem forward_poly : ComputableInPolyTime (L.forward M C)
    (encProd encLeafInstance encBits) encBits := by
  have ha := ComputableInPolyTime.fst encLeafInstance encBits
  exact (encode_poly M C).comp ((L.adapt_poly.comp ha).prod (relabel_poly ha (.snd _ _)))

theorem inverse_poly : ComputableInPolyTime (L.inverse M)
    (encProd encLeafInstance encBits) encBits := by
  have ha := ComputableInPolyTime.fst encLeafInstance encBits
  exact relabel_poly ha ((decode_poly M).comp ((L.adapt_poly.comp ha).prod (.snd _ _)))

theorem forward_ok (v : Name) (hv : a.IsLeaf v) :
    (L.cube M a).MarkedBitString (L.forward M C (a,v)) ∧
      L.inverse M (a,L.forward M C (a,v)) = v := by
  obtain ⟨hm,he⟩ := encodedBits M _ C _ (L.transport a v hv)
  refine ⟨(markedBits_iff _ _ _).mpr hm,?_⟩
  simp only [inverse,forward,he,twice]

theorem inverse_ok (w : Name) (hw : (L.cube M a).MarkedBitString w) :
    a.IsLeaf (L.inverse M (a,w)) ∧ L.forward M C (a,L.inverse M (a,w)) = w := by
  obtain ⟨hl,he⟩ := decodedBits M (L.adapt a) C w ((markedBits_iff _ _ _).mp hw)
  refine ⟨L.back a _ hl,?_⟩
  simp only [inverse,forward,twice,he]

theorem size : ∃ bound : ℕ → ℕ, Cslib.PolynomiallyBounded bound ∧
    ∀ (a : LeafInstance) (e : CubeEventIndex (L.cube M a).n),
      booleanFormulaNodeCount ((L.cube M a).E e) ≤ bound (encLeafInstance a).length := by
  obtain ⟨c,d,h⟩ := ((program_poly M).comp L.adapt_poly).polyBounded_length.exists_le
  refine ⟨fun n => 103 * (c * (n+1)^d) + 113,by fun_prop,fun a e => ?_⟩
  exact (program_bound M _ e).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h a)) _)

end Loader
end SmithOdd.CubeFormula
