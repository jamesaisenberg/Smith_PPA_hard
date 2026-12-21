import ShortRecords
import SmithOdd.HubReduction
import SmithOdd.LeafLookupPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
A polynomial-time search reduction into *this* public test. The statement
at the graph boundary makes the remaining hypotheses explicit. Only the
generic hub and doubling theorems are used on the graph side.
-/
namespace SmithOdd.Short
open Undirected Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Hub

theorem unpack_poly : ComputableInPolyTime (fun p : Known × Name => unpack p.1.val p.2)
    (encProd encKnown encBits) encBits :=
  bitsTakeWithInput (bitsDropWithInput (.snd _ _) (.const 1))
    (Book.val_poly.comp (.fst encKnown encBits)).fst'

theorem other_reduces_find : SearchReducible encKnown encKnown Other Find := by
  refine ⟨id,fun p => unpack p.1.val p.2,.id',unpack_poly,?_,fun z w h => ((find_iff z w).mp h).1⟩
  intro z hz
  obtain ⟨u,hu⟩ := mem_searchDomain.mp hz
  obtain ⟨h1,h2,_⟩ := (other_iff z u).mp hu
  have good : goodLeaf z.val u := ⟨h1,h2⟩
  refine mem_searchDomain.mpr ⟨key z.val u,(find_iff z _).mpr ?_⟩
  rw [recover_key good]
  exact ⟨hu,rfl⟩

theorem leaf_reduces_find : SearchReducible encLeaf encKnown Leaf Find :=
  normalize_reduction.trans other_reduces_find

/-- Unconditional. The searched objects are complete canonical left records.
No previous SMITH hardness theorem is used to prove this result. -/
theorem find_hard : SearchHard @PPA encKnown Find :=
  Leaf_searchComplete.2.trans leaf_reduces_find

theorem find_total : IsTotalSearch Find := by
  intro z
  obtain ⟨u,hu⟩ := isTotalSearch_Leaf z.val
  obtain ⟨h1,h2,_⟩ := (other_iff z u).mp hu
  refine ⟨key z.val u,(find_iff z _).mpr ?_⟩
  rw [recover_key (show goodLeaf z.val u from ⟨h1,h2⟩)]
  exact ⟨hu,rfl⟩

/-- A completed realization would show that marked hub states are exactly
the public changes. No restriction to a single chord in this interface. -/
structure Realization where
  wires : Known → Wiring
  emit : Known → Name → Code
  read : Known × Code → Name
  exactStates : ∀ z d, (state d).Valid (wires z).layout ↔
    ∃ s, change z.val s true false ∧ state d = state (emit z s)
  inverse : ∀ z d s, change z.val s true false → state d = state (emit z s) → read (z,d) = s

namespace Realization
variable (C : Realization)

def family : Family Known where
  wires := C.wires
  initial z := C.emit z (knownKey z)
  valid z := (C.exactStates _ _).mpr ⟨_,startChange z,rfl⟩

structure Poly (C : Realization) : Prop where
  wiring : C.family.Poly encKnown
  read : ComputableInPolyTime C.read (encProd encKnown encCode) encBits

theorem new_iff (z : Known) (d : Code) :
    C.family.New z (state d) ↔ ∃ s, Find z s ∧ state d = state (C.emit z s) := by
  constructor
  · rintro ⟨h,hne⟩
    obtain ⟨s,hs,he⟩ := (C.exactStates z d).mp h
    refine ⟨s,⟨hs,?_⟩,he⟩
    rintro rfl
    exact hne he
  · rintro ⟨s,⟨hs,hne⟩,he⟩
    refine ⟨(C.exactStates z d).mpr ⟨_,hs,he⟩,fun h => hne ?_⟩
    exact (C.inverse z d s hs he).symm.trans (C.inverse z d _ (startChange z) h)

theorem search (hf : C.Poly) :
    SearchReducible encKnown encKnown Find C.family.Change := by
  let D : Decoder encCode := Decoder.pair Decoder.nat
    (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
  refine ⟨id,fun z => C.read (z.1,D.decode z.2),.id',?_,?_,?_⟩
  · exact hf.read.comp ((ComputableInPolyTime.fst encKnown encBits).prod
      (D.computableInPolyTime.comp (ComputableInPolyTime.snd encKnown encBits)))
  · intro z hz
    obtain ⟨s,hs⟩ := mem_searchDomain.mp hz
    exact mem_searchDomain.mpr ⟨encCode (C.emit z s),_,
      (C.new_iff z _).mpr ⟨_,hs,rfl⟩,rfl⟩
  · rintro z _ ⟨d,h,rfl⟩
    change Find z (C.read (z,D.decode (encCode d)))
    rw [D.decode_enc]
    obtain ⟨s,hs,he⟩ := (C.new_iff z d).mp h
    rw [C.inverse z d s hs.1 he]
    exact hs

theorem reduction (hf : C.Poly) : SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  leaf_reduces_find.trans ((C.search hf).trans (C.family.reduction hf.wiring))

theorem hardness (hf : C.Poly) : PPAHardnessGoal :=
  ppaHardness_iff_leaf_reduces.mpr (C.reduction hf)
end Realization
end SmithOdd.Short

#print axioms SmithOdd.Short.find_hard
#print axioms SmithOdd.Short.Realization.reduction
