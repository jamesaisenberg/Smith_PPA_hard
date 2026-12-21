module
public import SmithOdd.LeafActive
public import SmithOdd.SelectorJoint

/-! The exterior is used only in the direction needed to lift cuts.
Any other closed components in the rest of the board are harmless. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

structure Window where
  width : ℕ
  port : ℕ → ℕ
  allows : Color ℕ → Prop

namespace Window
variable (E : Window) {C : ChordRing}

def Joined (C : ChordRing) (w : Pairing.Wiring) :=
  ∀ g h : Color ℕ, (∀ i < C.r, g (E.port i) = h i) → E.allows g → Respects w h →
    (∀ i < E.width, g i = h 0) ∧ (∀ i < C.r+C.n, h i = h 0)

def Cuts (C : ChordRing) :=
  ∀ j c m, ChordParity.Exit C.n C.l (C.l+6) j c m → ¬ E.Joined C (C.physical j c m)

def writer (a t x : Bool) : Window :=
  ⟨38,SelectorBlock.port,Respects (SelectorBlock.outside a t x)⟩

theorem base_cuts (a t x : Bool) : (writer a t x).Cuts ChordRing.base :=
  fun _ _ _ he => SelectorBlock.joint_active a t x he

end Window

namespace Site
variable {D : Scheme} {C : ChordRing} (A : Site D C)

/-- The window need not account for every exterior vertex. It has to
extend each local coloring and preserve any color differences. -/
def Exposes (b : ℕ → Bool) (E : Window) :=
  ∀ g, E.allows g → ∃ f, A.Exterior b f ∧ A.Binds f (g ∘ E.port) ∧
    ((∀ x, A.raw.Outside A.y x → f x = f 0) → ∀ i < E.width, g i = f 0)

def Covered := ∀ b, ∃ E : Window, A.Exposes b E ∧ E.Cuts C

variable {d₀ : Move} {b₀ : ℕ → Bool} (init : A.raw.Accept d₀ b₀)
include init

theorem no_test (ha : A.Covered) {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit C.n C.l (C.l+6) j c m) (b : ℕ → Bool) : ¬ A.test j c b := by
  obtain ⟨E,hE,hc⟩ := ha b
  intro ht
  apply hc j c m he
  intro g h hp hg hh
  obtain ⟨f,hf,hb,hs⟩ := hE g hg
  have hb' : A.Binds f h := ⟨hb.1.trans (hp 0 C.many),
    fun i hi => (hb.2 i hi).trans (hp i (positive_mem.mp hi).2)⟩
  have hn : ¬ A.Separated f h := fun hne => A.reject init he hf hh hb' hne ht
  unfold Separated at hn
  push Not at hn
  rw [← hb'.1]
  refine ⟨hs hn.1,?_⟩
  intro i hi
  by_cases hlt : i < C.r
  · by_cases hz : i = 0
    · subst i; exact hb'.1.symm
    exact (hb'.2 i (positive_mem.mpr ⟨by omega,hlt⟩)).symm.trans (hn.1 _ (A.outside hlt))
  · rw [show i = C.r + (i-C.r) by omega]
    exact hn.2 _ (by omega)

theorem ordinary (ha : A.Covered) {d : Move} (hd : d.Valid A.raw.B)
    (hr : d.ring = A.y) (hl : d.label A.raw.B ≠ A.raw.B.pos A.y C.l)
    (hu : d.label A.raw.B ≠ A.raw.B.pos A.y (C.l+6)) (b : ℕ → Bool) : ¬ A.raw.Accept d b := by
  rcases d with ⟨k,j⟩
  change k = A.y at hr
  subst k
  have hn : j ≠ 0 := fun h => A.raw.B.child_ne A.child (hd.1.2.2.1 h)
  have hodd : j % 2 = 1 := hd.2.resolve_left hn
  have hj : j < C.n := A.len ▸ (show j < A.raw.B.size A.y from hd.1.2.1)
  simp only [Move.label,ite_eq_right hn] at hl hu
  have he : ChordParity.Exit C.n C.l (C.l+6) j false (Ring.forced j) :=
    (ChordParity.active_iff C.parity false).mpr ⟨by omega,hj,fun h => hl (by rw [h]),
      fun h => hu (by rw [h]),hodd,fun _ _ => rfl⟩
  rw [← A.raw.accept_iff init hd,Raw.test_iff init hd.1,Move.label,ite_eq_right hn]
  exact A.no_test init ha he b

theorem extra (ha : A.Covered) {j : ℕ}
    (hj : j = C.l+1 ∨ j = C.l+3 ∨ j = C.l+5) (b : ℕ → Bool) :
    ¬ A.raw.ExtraTest A.y C.l j b := by
  have hl := C.parity.left
  have he : ChordParity.Exit C.n C.l (C.l+6) j true (ChordParity.fourForced C.l (C.l+6) j) :=
    (ChordParity.active_iff C.parity true).mpr ⟨by omega,by omega,by omega,fun _ _ => rfl⟩
  exact A.no_test init ha he b

end Site
end SmithOdd.Hub
