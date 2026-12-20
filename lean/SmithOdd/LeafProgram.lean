module

public import SmithOdd.LeafBridge
public import SmithOdd.SealPhases
public import SmithOdd.HubProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
The logical compiler can be specified on paired boards and passive bits.
Seal.board_iff and the ordinary report decoder handle arbitrary tour codes.
-/

@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM SmithOdd.Hub

/-- The provisional pairing still has ports at both tips. Only moves away
from those two tips must be tested in the ordinary phase system. -/
structure BoardCompiler where
  board : Known → Paired
  k : Known → ℕ
  l : Known → ℕ
  child : ∀ z, k z ∈ (board z).B.children
  chord : ∀ z, ChordParity.Layout ((board z).B.size (k z)) (l z) (l z + 6)
  tips : ∀ z, (board z).mate ((board z).B.pos (k z) (l z)) = (board z).B.pos (k z) (l z + 6)
  cuts : ∀ z, Seal.Cuts (child z) (chord z) (tips z)
  exit : Known → Move
  valid : ∀ z, (exit z).Valid (board z).B
  away : ∀ z, (exit z).label (board z).B ≠ (board z).B.pos (k z) (l z) ∧
    (exit z).label (board z).B ≠ (board z).B.pos (k z) (l z + 6)
  setting : (z : Known) → Event z.val → ℕ → Bool
  acceptance : ∀ z (d : Move) b, d.Valid (board z).B →
    d.label (board z).B ≠ (board z).B.pos (k z) (l z) →
    d.label (board z).B ≠ (board z).B.pos (k z) (l z + 6) →
    ((board z).Accepts d b ↔ d = exit z ∧
      ∃ e, TestChange e ∧ d.Same (board z).B b (setting z e))
  extract : Known × Report → Name
  reads : ∀ z e, TestChange e →
    extract (z, (exit z).report (board z).B (setting z e)) = pack e

namespace BoardCompiler
variable (C : BoardCompiler)

def program : Program Known where
  board := C.board
  start := C.exit
  bits z := C.setting z (initial z)
  valid := C.valid
  accepted z := (C.acceptance z _ _ (C.valid z) (C.away z).1 (C.away z).2).mpr
    ⟨rfl,_,supplied z,fun _ _ _ => rfl⟩

def compiler : Compiler where
  build z := Seal.atChild _ _ _ _ (C.child z) (C.chord z) (C.tips z)
  encode z e := (C.exit z).write (C.board z).B (C.setting z e)
  extract p := C.extract (p.1,(C.board p.1).B.decode p.2)
  connected_iff z c := by
    rw [Seal.board_iff (C.child z) (C.chord z) (C.tips z) (C.cuts z)]
    constructor
    · rintro ⟨d,b,hd,ha,h1,h2,he⟩
      obtain ⟨rfl,e,ht,hb⟩ := (C.acceptance z d b hd h1 h2).mp ha
      exact ⟨e,ht,he.trans ((Move.state_eq_iff hd.1 hd.1 _ _).mpr ⟨rfl,hb⟩)⟩
    · rintro ⟨e,ht,he⟩
      exact ⟨_,_,C.valid z,
        (C.acceptance z _ _ (C.valid z) (C.away z).1 (C.away z).2).mpr
          ⟨rfl,_,ht,fun _ _ _ => rfl⟩,(C.away z).1,(C.away z).2,he⟩
  reads z d e he hc := by
    rw [(C.board z).B.decode_eq (C.valid z).1 d (C.setting z e) hc]
    exact C.reads z e he

structure Poly (C : BoardCompiler) : Prop where
  program : C.program.Poly encKnown
  child : ComputableInPolyTime C.k encKnown encNat
  tip : ComputableInPolyTime C.l encKnown encNat
  extract : ComputableInPolyTime C.extract (encProd encKnown encReport) encBits

theorem efficient (h : C.Poly) : C.compiler.Poly := by
  refine ⟨h.program.wires,?_,h.program.initial,?_⟩
  · exact (h.program.board.pos .id' h.child h.tip).binary_add' (.const 3)
  · exact h.extract.comp ((ComputableInPolyTime.fst encKnown encCode).prod h.program.board.decode)

theorem hardness (h : C.Poly) : PPAHardnessGoal :=
  C.compiler.hardness (C.efficient h)

end BoardCompiler
end SmithOdd.Undirected
