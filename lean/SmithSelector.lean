import SmithOdd.SelectorBlock
import SmithOdd.LeafSelection

/-!
Local interface checks for the single-template schedule. Run from the
built project with lake env lean -j1 -DautoImplicit=false SmithSelector.lean.
The results use the actual wiring and the existing three-valued option type.
They concern the local matching tests and the logical exchange rule only.
-/

namespace SmithOdd.SingleTemplate

open SelectorBlock Undirected

/-- Specify both endpoints and the third pairing on the actual selector matching. -/
def Realizes (a t x y beforeBit afterBit : Bool) : Prop :=
  test left a t x y = beforeBit ∧ test right a t x y = afterBit ∧
    test thirdRow a t x y = (beforeBit ^^ afterBit)

private theorem realizes_of (a t x y u v : Bool)
    (hu : old a y = u) (hv : new a t x y = v) : Realizes a t x y u v := by
  obtain ⟨_, hl, hr, hm⟩ := centers a t x y
  refine ⟨hl.trans hu, hr.trans hv, ?_⟩
  rw [hm, ← hu, ← hv]
  unfold new
  cases old a y <;> cases t <;> cases x <;> rfl

theorem write (a b w : Bool) :
    Realizes true a (!b) w (!w) (w == (a && b)) := by
  apply realizes_of <;> cases a <;> cases b <;> cases w <;> rfl

theorem nor (a b w : Bool) :
    Realizes true (!a) b w (!w) (w == !(a || b)) := by
  apply realizes_of <;> cases a <;> cases b <;> cases w <;> rfl

theorem initialChoice (a y x : Bool) :
    Realizes false a y x false (a && !y) := by
  apply realizes_of <;> cases a <;> cases y <;> cases x <;> rfl

/-- On every legal pair the selector alone already tests option membership. -/
theorem color (s : Pair) (x y : Bool) :
    Realizes s.A s.T x y (free s y) (s.contains x y) := by
  apply realizes_of <;> cases s <;> cases x <;> cases y <;> rfl

theorem publicVeto (d x : Bool) :
    Realizes true d (!x) false true (!(d && x)) := by
  apply realizes_of <;> cases d <;> cases x <;> rfl

theorem finalChoice (valid c : Bool) :
    Realizes false valid false c false valid := by
  apply realizes_of <;> cases valid <;> cases c <;> rfl

theorem leftValidity (valid : Bool) :
    Realizes true true false valid (!valid) valid := by
  apply realizes_of <;> cases valid <;> rfl

theorem zeroCheck (w : Bool) :
    Realizes true true true w (!w) (!w) := by
  apply realizes_of <;> cases w <;> rfl

/-- If the two banks express the same condition under H, any partially installed
second bank preserving all its own passing assignments is harmless. Apply the
lemma with the banks interchanged for the removal half of the exchange. -/
theorem exchange (H U V partialV : Prop) (h : (H ∧ U) ↔ (H ∧ V))
    (prefix_ok : V → partialV) : ((H ∧ U) ∧ partialV) ↔ (H ∧ U) :=
  ⟨And.left, fun hu => ⟨hu, prefix_ok (h.mp hu).2⟩⟩

end SmithOdd.SingleTemplate

#print axioms SmithOdd.SingleTemplate.nor
#print axioms SmithOdd.SingleTemplate.color
