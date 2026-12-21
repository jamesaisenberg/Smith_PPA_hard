module

public import SmithOdd.HubReduction
public import SmithOdd.LeafSelection
public import SmithOdd.Seal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
Exact remaining interface to the existing hub and doubling reductions.
The graph statement is conditional on the construction and its time bounds.
Only connected hub states, up to semantic equality of omitted edges, matter.
-/

@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM SmithOdd.Hub

structure Compiler where
  build : Known → Seal
  encode : (z : Known) → Event z.val → Code
  extract : Known × Code → Name
  connected_iff : ∀ z d, (state d).Valid (build z).wiring.layout ↔
    ∃ e, TestChange e ∧ state d = state (encode z e)
  reads : ∀ z d e, TestChange e → state d = state (encode z e) → extract (z,d) = pack e

namespace Compiler
variable (C : Compiler)

def family : Family Known where
  wires z := (C.build z).wiring
  initial z := C.encode z (initial z)
  valid z := (C.connected_iff z _).mpr ⟨_,supplied z,rfl⟩

theorem injective (z : Known) (e f : Event z.val) (he : TestChange e) (hf : TestChange f)
    (h : state (C.encode z e) = state (C.encode z f)) : e = f := by
  have hpack := (C.reads z _ e he rfl).symm.trans (C.reads z _ f hf h)
  have hn : e.l.name = f.l.name := congrArg (List.drop 2) hpack
  exact ((testChange_iff e).mp he).2.2.trans
    ((congrArg (eventOf z.val) hn).trans ((testChange_iff f).mp hf).2.2.symm)

theorem new_iff (z : Known) (d : Code) :
    C.family.New z (state d) ↔
    ∃ e, TestChange e ∧ e ≠ initial z ∧ state d = state (C.encode z e) := by
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨e,he,hc⟩ := (C.connected_iff z d).mp h
    exact ⟨e,he,fun herr => hn (hc.trans (congrArg (fun u => state (C.encode z u)) herr)),hc⟩
  · rintro ⟨e,he,hn,hc⟩
    exact ⟨(C.connected_iff z d).mpr ⟨_,he,hc⟩,fun h =>
      hn (C.injective z e _ he (supplied z) (hc.symm.trans h))⟩

theorem to_states (hg : ComputableInPolyTime C.extract (encProd encKnown encCode) encBits) :
    SearchReducible encKnown encKnown FindChange C.family.Change := by
  let D : Decoder encCode := Decoder.pair Decoder.nat
    (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
  refine ⟨id,fun z => C.extract (z.1,D.decode z.2),.id',?_,?_,?_⟩
  · exact hg.comp ((ComputableInPolyTime.fst encKnown encBits).prod
      (D.computableInPolyTime.comp (ComputableInPolyTime.snd encKnown encBits)))
  · intro z hz
    obtain ⟨_,e,he,hn,_⟩ := mem_searchDomain.mp hz
    exact mem_searchDomain.mpr ⟨encCode (C.encode z e),_,
      (C.new_iff z _).mpr ⟨_,he,hn,rfl⟩,rfl⟩
  · rintro z _ ⟨d,hd,rfl⟩
    change FindChange z (C.extract (z,D.decode (encCode d)))
    rw [D.decode_enc]
    obtain ⟨e,he,hn,hc⟩ := (C.new_iff z d).mp hd
    exact ⟨e,he,hn,C.reads z d e he hc⟩

structure Poly (C : Compiler) : Prop where
  base : Efficient encKnown (fun z => (C.build z).W)
  tip : ComputableInPolyTime (fun z => (C.build z).i) encKnown encNat
  start : ComputableInPolyTime (fun z => C.encode z (initial z)) encKnown encCode
  extract : ComputableInPolyTime C.extract (encProd encKnown encCode) encBits

theorem reduction (hf : C.Poly) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  normalize_reduction.trans (changes_reduction.trans
    ((C.to_states hf.extract).trans (C.family.reduction
       ⟨Seal.efficient (F := C.build) hf.base hf.tip,hf.start⟩)))

theorem hardness (hf : C.Poly) : PPAHardnessGoal :=
  ppaHardness_iff_leaf_reduces.mpr (C.reduction hf)

end Compiler
end SmithOdd.Undirected
