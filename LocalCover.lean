module

public import ExpansionCost

@[expose] public section

/-! Restrict an actual matching to the unchorded board. The wraparound
edge of row zero never occurs in this restriction. At every row of the
board the bits now obey local equations, with a possible extra omission
at each chord tip. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Cslib.Complexity
variable {F : Frame} {A : F.PairedEnds} {a : ℕ} {d : Code}

def projection (F : Frame) (d : Code) (x y : ℕ) :=
  (state d).missing x y ∧ F.B.core.toSimpleGraph.Adj x y

theorem records (F : Frame) (d : Code) :
    F.B.Records (F.B.read d) (F.projection d) := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h.2.symm⟩,?_,?_⟩
  · exact SimpleGraph.Adj.symm (G := (Graph.mk [] d.2).toSimpleGraph) h.1
  · intro i hi k hk
    exact (and_iff_left (F.B.ring_adj hi hk)).trans (Graph.adjBool_eq_true_iff _ _ _).symm
  · intro i hi
    exact (and_iff_left (F.B.link_adj hi)).trans (Graph.adjBool_eq_true_iff _ _ _).symm

def Matching (A : F.PairedEnds) (a : ℕ) (d : Code) :=
  A.wiring.layout.MatchingExcept (state d).missing (F.atCore a)

def chordBit (F : Frame) (d : Code) (i : ℕ) :=
  (Graph.mk [] d.2).adjBool (F.B.pos i 11) (F.B.pos i 17)

theorem chordBit_iff (F : Frame) (d : Code) (i : ℕ) :
    F.chordBit d i = true ↔ (state d).missing (F.B.pos i 11) (F.B.pos i 17) :=
  Graph.adjBool_eq_true_iff _ _ _

namespace Matching
variable (h : Matching A a d)
include h

theorem internal {x y : ℕ} (he : (state d).missing x y) : F.core.toSimpleGraph.Adj x y := by
  obtain ⟨hx,hy,ha⟩ := Hub.Layout.MatchingExcept.internal h he
  exact (A.wiring.central_adj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)).mp ha

theorem seam : (F.B.read d).bit 0 F.endSlot = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  have hm := ((F.records d).horiz 0 F.B.root _ F.end_lt).mpr ht
  have he : F.B.next 0 F.endSlot = 0 := by
    have := F.B.zero_lt F.B.root
    unfold Board.next endSlot; rw [ite_eq_left (by omega)]
  rw [he] at hm
  rcases (F.adj F.last F.first).mp (h.internal hm.1) with ⟨_,hs⟩|⟨i,hi,hc⟩
  · exact hs (.inl ⟨rfl,rfl⟩)
  · exact F.root_clear F.end_lt ⟨i,hi,hc.imp And.left And.right⟩

theorem covered {x : ℕ} (hx : x ∈ F.B.core.vertices)
    (hc : ∀ y, (state d).missing x y → ¬ F.Chord x y) :
    Covered (F.projection d) (F.atCore a) x := by
  refine ⟨fun he y hy => Hub.Layout.MatchingExcept.uncovered h y (he ▸ hy.1),?_⟩
  intro hn
  obtain ⟨y,hy,hu⟩ := Hub.Layout.MatchingExcept.cover h x (List.mem_toFinset.mpr hx) hn
  exact ⟨y,⟨hy,((F.adj x y).mp (h.internal hy) |>.resolve_right (hc y hy)).1⟩,fun w hw => hu w hw.1⟩

theorem plain {x : ℕ} (hx : x ∈ F.B.core.vertices) (ht : ¬ F.Tip x) :
    Covered (F.projection d) (F.atCore a) x := by
  apply h.covered hx
  rintro _ _ ⟨i,hi,hc⟩
  exact ht ⟨i,hi,hc.imp And.left And.right⟩

theorem ring_cover {i k : ℕ} (hi : i ∈ F.B.children) (hk : k < F.B.size i)
    (hc : F.chordBit d i = false ∨ (k ≠ 11 ∧ k ≠ 17)) :
    Covered (F.projection d) (F.atCore a) (F.B.pos i k) := by
  apply h.covered (F.B.pos_mem (F.B.child hi) hk)
  rintro y hy ⟨j,hj,⟨he,rfl⟩|⟨rfl,he⟩⟩
  · obtain ⟨rfl,rfl⟩ := (F.B.pos_eq (F.B.child hi) hk (F.B.child hj) (F.lt11 hj)).mp he
    exact Bool.false_ne_true ((hc.resolve_right (by simp)).symm.trans
      ((F.chordBit_iff d _).mpr hy))
  · obtain ⟨rfl,rfl⟩ := (F.B.pos_eq (F.B.child hi) hk (F.B.child hj) (F.lt17 hj)).mp he
    exact Bool.false_ne_true ((hc.resolve_right (by simp)).symm.trans
      ((F.chordBit_iff d _).mpr (Hub.Layout.MatchingExcept.symm h hy)))

theorem tip_gap {i k : ℕ} (hi : i ∈ F.B.children)
    (hc : F.chordBit d i = true) (ht : k = 11 ∨ k = 17) :
    ChordParity.Gap k ((F.B.read d).bit i) := by
  have hx := (F.chordBit_iff d i).mp hc
  have hr := F.lt17 hi
  have hk : k < F.B.size i := by omega
  have hn : k ≠ 0 := by omega
  have empty (y : ℕ) (he : F.projection d (F.B.pos i k) y) : False := by
    rcases ht with rfl|rfl
    · exact F.no_chord hi ((Hub.Layout.MatchingExcept.partner h he.1 hx) ▸ he.2)
    · exact F.no_chord hi ((Hub.Layout.MatchingExcept.partner h he.1
        (Hub.Layout.MatchingExcept.symm h hx)) ▸ he.2.symm)
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hb
    rw [show k-1 = F.B.prev i k by simp [Board.prev,hn]] at hb
    have hm := ((F.records d).horiz _ (F.B.child hi) _ (F.B.prev_lt hk)).mpr hb
    rw [F.B.next_prev hk] at hm
    exact empty _ ((F.records d).symm hm)
  · exact Bool.eq_false_iff.mpr fun hb =>
      empty _ (((F.records d).horiz _ (F.B.child hi) _ hk).mpr hb)

end Matching
end SmithOdd.Short.Geometry.Frame
