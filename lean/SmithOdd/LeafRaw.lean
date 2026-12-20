module
public import SmithOdd.LeafPayload

/-! A sufficient compiler interface before contraction. This formulation
uses the color tests on concrete lists of wires. Its public row is specified
in logical record order. The proof supplies the compressed mate map, initial
board state, report decoder and their time bounds. -/
@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SmithOdd.Hub

open Payload

/-- Output data before applying wire suppression. The provisional chord
is a direct pair in the list, never a bridge. -/
structure RawCompiler where
  raw : Known → Raw
  trace : Known → CircuitCode
  k : Known → ℕ
  l : Known → ℕ
  slot : Known → ℕ
  room : ∀ z, z.val.1 < (raw z).shape.children.length
  child : ∀ z, k z ∈ (raw z).B.children
  chord : ∀ z, ChordParity.Layout ((raw z).B.size (k z)) (l z) (l z + 6)
  wire : ∀ z, ((raw z).B.pos (k z) (l z),(raw z).B.pos (k z) (l z+6)) ∈ (raw z).wires
  publicSlot : ∀ z, slot z < (raw z).B.size 0 ∧ slot z % 2 = 1 ∧ slot z ∉ (raw z).B.children

namespace RawCompiler
variable (C : RawCompiler)

def setting (z : Known) (e : Event z.val) : ℕ → Bool :=
  flags (C.raw z).shape.children (word (C.trace z) e.l.name)

theorem valid (z : Known) : (exitAt (C.slot z)).Valid (C.raw z).B :=
  ⟨⟨(C.raw z).B.root,(C.publicSlot z).1,fun _ => rfl,fun _ => (C.publicSlot z).2.2⟩,
   Or.inr (C.publicSlot z).2.1⟩

theorem positive (z : Known) : C.slot z ≠ 0 := by
  have h := (C.publicSlot z).2.1
  omega

theorem away (z : Known) {j : ℕ} (hj : j < (C.raw z).B.size (C.k z)) :
    (exitAt (C.slot z)).label (C.raw z).B ≠ (C.raw z).B.pos (C.k z) j := by
  intro he
  simp [exitAt,Move.label,C.positive z] at he
  have he' := ((C.raw z).B.pos_eq (C.raw z).B.root (C.publicSlot z).1
    ((C.raw z).B.child (C.child z)) hj).mp he
  exact (C.raw z).B.child_ne (C.child z) he'.1.symm

/-- All remaining connectivity obligations concern unsuppressed networks. -/
structure Correct (C : RawCompiler) : Prop where
  ordinary : ∀ z (d : Move) b, d.Valid (C.raw z).B →
    d.label (C.raw z).B ≠ (C.raw z).B.pos (C.k z) (C.l z) →
    d.label (C.raw z).B ≠ (C.raw z).B.pos (C.k z) (C.l z + 6) →
    ((C.raw z).Accept d b ↔ d = exitAt (C.slot z) ∧
      ∃ u, u.length = z.val.1 ∧ oddAt z.val u = true ∧
        Stores (C.raw z).shape.children b (word (C.trace z) u))
  exceptional : ∀ z j, j = C.l z+1 ∨ j = C.l z+3 ∨ j = C.l z+5 →
    ∀ b, ¬(C.raw z).ExtraTest (C.k z) (C.l z) j b

structure Poly (C : RawCompiler) : Prop where
  shape : Shape.Poly encKnown (fun z => (C.raw z).shape)
  wires : ComputableInPolyTime (fun z => (C.raw z).wires) encKnown encEdgeList
  bridges : ComputableInPolyTime (fun z => (C.raw z).bridges) encKnown encEdgeList
  trace : ComputableInPolyTime C.trace encKnown Cslib.Circuits.Boolean.encCode
  child : ComputableInPolyTime C.k encKnown encNat
  tip : ComputableInPolyTime C.l encKnown encNat
  slot : ComputableInPolyTime C.slot encKnown encNat

variable {C} (H : C.Correct)
include H

theorem acceptance (z : Known) (d : Move) (b : ℕ → Bool) (hd : d.Valid (C.raw z).B)
    (h₁ : d.label (C.raw z).B ≠ (C.raw z).B.pos (C.k z) (C.l z))
    (h₂ : d.label (C.raw z).B ≠ (C.raw z).B.pos (C.k z) (C.l z+6)) :
    (C.raw z).Accept d b ↔ d = exitAt (C.slot z) ∧
      ∃ e, TestChange e ∧ d.Same (C.raw z).B b (C.setting z e) := by
  rw [H.ordinary z d b hd h₁ h₂]
  apply and_congr_right
  rintro rfl
  constructor
  · rintro ⟨u,hn,ho,hs⟩
    exact ⟨eventOf z.val u,(testChange_iff _).mpr ⟨hn,ho,rfl⟩,
      (stores_iff _ (C.positive z) _ _).mp hs⟩
  · rintro ⟨e,ht,hs⟩
    obtain ⟨hn,ho,_⟩ := (testChange_iff e).mp ht
    exact ⟨_,hn,ho,(stores_iff _ (C.positive z) _ _).mpr hs⟩

theorem given (z : Known) :
    (C.raw z).Accept (exitAt (C.slot z)) (C.setting z (initial z)) := by
  have hr := (C.chord z).inside
  exact (acceptance H z _ _ (C.valid z) (C.away z (by omega)) (C.away z hr)).mpr
    ⟨rfl,_,supplied z,fun _ _ _ => rfl⟩

def plan (H : C.Correct) : Plan Known where
  raw := C.raw
  start z := exitAt (C.slot z)
  bits z := C.setting z (initial z)
  valid := C.valid
  accepted := given H

def assemble (H : C.Correct) : BoardCompiler where
  board z := (C.raw z).paired (given H z)
  k := C.k
  l := C.l
  child := C.child
  chord := C.chord
  tips z := Raw.tips (given H z) (C.child z) (C.chord z) (C.wire z)
  cuts z := (Raw.cuts_iff (given H z) (C.child z) (C.chord z) (C.wire z)).mpr
    (H.exceptional z)
  exit z := exitAt (C.slot z)
  valid := C.valid
  away z := by
    have hr := (C.chord z).inside
    exact ⟨C.away z (by omega),C.away z hr⟩
  setting := C.setting
  acceptance z d b hd ha hb := ((C.raw z).accept_iff (given H z) hd).trans
    (acceptance H z d b hd ha hb)
  extract := Payload.extract
  reads z := Payload.reads z (C.raw z).shape (C.slot z) (C.trace z) (C.room z)

theorem plan_poly (h : C.Poly) : (plan H).Poly encKnown :=
  ⟨h.shape,h.wires,h.bridges,(ComputableInPolyTime.const 0).prod h.slot,
    flags_poly h.shape h.trace⟩

theorem efficient (h : C.Poly) : (assemble H).Poly :=
  ⟨(plan H).efficient (plan_poly H h),h.child,h.tip,extract_poly⟩

theorem reduction (h : C.Poly) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  (assemble H).compiler.reduction ((assemble H).efficient (efficient H h))

theorem hardness (h : C.Poly) : PPAHardnessGoal :=
  ppaHardness_iff_leaf_reduces.mpr (reduction H h)

end RawCompiler
end SmithOdd.Undirected
