import PathMain
import SmithOdd.LeafBridge

/-! Relate the full tapes of the path calculation to the independent
event interface of a graph compiler. The only data shared by the two
encodings are the normalized input and the underlying vertex name. -/

namespace SmithOdd.Short.Transport
open Cslib.Complexity Undirected Hub Turing.MultiTapeTM ComputableInPolyTime
open SmithOdd.Short.Tape

variable (M : Networks) (z : Known)

def tape (u : Name) := publicTape M z (key z.val u)
def vertexOf (w : Name) := unpack z.val (w.take (leftSize z.val))

theorem recover {u : Name} (h : goodLeaf z.val u) : vertexOf z (tape M z u) = u := by
  have hc : change z.val (key z.val u) true false :=
    change_iff.mpr ⟨_,h,rfl,rfl,rfl⟩
  rw [vertexOf,tape,public_inverse M z _ hc,recover_key h]

theorem good_iff (w : Name) : Accepted M z w ↔
    ∃ u, goodLeaf z.val u ∧ w = tape M z u := by
  rw [accepted_iff]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨u,hu,rfl,_⟩ := change_iff.mp hs
    exact ⟨_,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,change_iff.mpr ⟨_,hu,rfl,rfl,rfl⟩,rfl⟩

theorem canonical (w : Name) : PathTape M z w ↔
    goodLeaf z.val (vertexOf z w) ∧ tape M z (vertexOf z w) = w := by
  rw [path_tape_iff,good_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [recover M z hu]
    exact ⟨hu,rfl⟩
  · rintro ⟨hu,he⟩
    exact ⟨_,hu,he.symm⟩

theorem vertex_cost : ComputableInPolyTime (fun q : Known × Name => vertexOf q.1 q.2)
    (encProd encKnown encBits) encBits :=
  unpack_poly.comp ((ComputableInPolyTime.fst _ _).prod read_poly)

theorem tape_cost : ComputableInPolyTime (fun q : Known × Name => tape M q.1 q.2)
    (encProd encKnown encBits) encBits := by
  have hu := ComputableInPolyTime.snd encKnown encBits
  have hz := ComputableInPolyTime.fst encKnown encBits
  exact (public_poly M).comp (hz.prod (formL_poly (Book.val_poly.comp hz)
    ((ComputableInPolyTime.const false).prod (hu.prod hu))))

variable (C : Undirected.Compiler)

/-- Reindex a marked graph by all accepted short tapes. The underlying
graph is exactly the one supplied by C. In particular this conversion
makes no assertion about the graph's internal geometry or size. -/
def reindex : Short.Layout M where
  wires := C.family.wires
  place q := C.encode q.1 (eventOf q.1.val (vertexOf q.1 q.2))
  phases q := tape M q.1 ((C.extract q).drop 2)
  classify := by
    intro a d
    rw [show C.family.wires a = (C.build a).wiring from rfl, C.connected_iff]
    constructor
    · rintro ⟨e,he,hd⟩
      obtain ⟨hn,ho,heq⟩ := (testChange_iff e).mp he
      have h : goodLeaf a.val e.l.name := ⟨hn,ho⟩
      refine ⟨_,(good_iff M a _).mpr ⟨_,h,rfl⟩,?_⟩
      dsimp only
      rw [recover M a h,← heq]
      exact hd
    · rintro ⟨w,hw,hd⟩
      obtain ⟨u,hu,rfl⟩ := (good_iff M a w).mp hw
      dsimp only at hd
      rw [recover M a hu] at hd
      exact ⟨eventOf a.val u,(testChange_iff (eventOf a.val u)).mpr ⟨hu.1,hu.2,rfl⟩,hd⟩
  inverse := by
    intro a d w hw hd
    obtain ⟨u,hu,rfl⟩ := (good_iff M a w).mp hw
    dsimp only at hd ⊢
    rw [recover M a hu] at hd
    rw [C.reads a d (eventOf a.val u) ((testChange_iff (eventOf a.val u)).mpr ⟨hu.1,hu.2,rfl⟩) hd]
    rfl

/-- The stronger encoder cost concerns every name, including malformed
inputs. The original compiler cost only concerned the supplied vertex. -/
def EncodeCost := ComputableInPolyTime
  (fun q : Known × Name => C.encode q.1 (eventOf q.1.val q.2))
  (encProd encKnown encBits) encCode

theorem efficient (hc : C.Poly) (he : EncodeCost C) : (reindex M C).Poly where
  wires := Seal.efficient (F := C.build) hc.base hc.tip
  place := he.comp ((ComputableInPolyTime.fst encKnown encBits).prod vertex_cost)
  phases := (tape_cost M).comp ((ComputableInPolyTime.fst encKnown encCode).prod
    (bitsDropWithInput hc.extract (.const 2)))

end SmithOdd.Short.Transport
#print axioms SmithOdd.Short.Transport.reindex
#print axioms SmithOdd.Short.Transport.efficient
