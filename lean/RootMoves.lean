import HoleRules

/-! Classification of all actual hub codes with the hole in the root
row or at the marked start. The missing seam enforces the unique choice
of the alternating phase even for a hole at the start. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Cslib.Complexity
variable {F : Frame} {A : F.PairedEnds} {a : ℕ} {d : Code} {v : Move}

def write (F : Frame) (a : ℕ) (v : Move) (b : ℕ → Bool) : Code :=
  (port a,(v.write F.B b).2)

theorem missing_write (F : Frame) (a : ℕ) (v : Move) (b : ℕ → Bool) :
    (state (F.write a v b)).missing = (state (v.write F.B b)).missing := rfl

theorem root_seam (h : v.Valid F.B) (hr : v.ring = 0)
    {b : ℕ → Bool} (hb : b 0 = true) :
    (v.marks b).bit 0 F.endSlot = false := by
  have hl := F.B.even _ F.B.root
  have hn := F.B.zero_lt F.B.root
  have hk := h.1.2.1
  rw [hr] at hk
  have he : F.endSlot % 2 = 1 := by unfold endSlot; omega
  have ha : v.slot ≤ F.endSlot := by unfold endSlot; omega
  rcases h.2 with hz|ho
  · simp [Move.marks,Move.bits,Move.atRing,hr,hz,Ring.alt,hb,he]
  · simp [Move.marks,Move.bits,Move.atRing,hr,show v.slot ≠ 0 by omega,
      Ring.forced,Nat.not_lt_of_ge ha,Ring.alt,show (F.endSlot-v.slot)%2 = 0 by omega]

theorem of_write (A : F.PairedEnds) (hv : F.Hole a v) (h : v.Valid F.B)
    (b : ℕ → Bool) (hs : (v.marks b).bit 0 F.endSlot = false) :
    Matching A a (F.write a v b) := by
  have ht := F.B.records_write (v.label F.B) (v.marks b)
  have hb := Board.marks_rules h b
  have he : F.B.next 0 F.endSlot = 0 := by
    have := F.B.zero_lt F.B.root
    unfold Board.next endSlot; rw [ite_eq_left (by omega)]
  have hn : ¬ (state (F.write a v b)).missing F.last F.first := by
    have ht' := ht.horiz _ F.B.root _ F.end_lt
    rw [he,hs] at ht'
    exact fun h => Bool.false_ne_true (ht'.mp h)
  have hc (x : ℕ) (hx : x ∈ F.B.core.vertices) :
      Covered (state (F.write a v b)).missing (F.atCore a) x := by
    rw [←hv.label]
    rcases (F.B.mem_core _).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
    · exact (ht.zero_iff _).mpr hb.1
    · exact (ht.rule_iff h.1.mem hi hk).mpr (hb.2 i hi k hk)
  refine ⟨?_,ht.symm,(hc _ (F.ends_core hv.port)).1 rfl,
    fun x hx => (hc x (List.mem_toFinset.mp hx)).2⟩
  intro x y hm
  obtain ⟨hx,hy⟩ := ht.endpoints hm
  refine ⟨List.mem_toFinset.mpr hx,List.mem_toFinset.mpr hy,
    (A.wiring.central_adj hx hy).mpr ((F.adj x y).mpr (.inl ⟨ht.internal hm,?_⟩))⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hn hm
  · exact hn (ht.symm hm)

namespace Matching
variable (h : Matching A a d)
include h

theorem unchorded (hv : F.Hole a v) (hr : v.ring = 0) :
    F.B.Records (F.B.read d) (state d).missing := by
  apply F.B.records_read
  intro x y hm
  rcases (F.adj _ _).mp (h.internal hm) with ⟨ha,_⟩|⟨i,hi,he⟩
  · exact ha
  have hn := h.no_extra hv hr _ hi
  rw [←Bool.not_eq_true,F.chordBit_iff] at hn
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hn hm).elim
  · exact (hn (Hub.Layout.MatchingExcept.symm h hm)).elim

theorem rules (hv : F.Hole a v) (hr : v.ring = 0) :
    F.B.Rules (v.label F.B) (F.B.read d) := by
  have ht := h.unchorded hv hr
  have hc (x : ℕ) (hx : x ∈ F.B.core.vertices) :
      Covered (state d).missing (v.label F.B) x := by
    rw [hv.label]
    exact ⟨fun he => he.symm ▸ Hub.Layout.MatchingExcept.uncovered h,
      Hub.Layout.MatchingExcept.cover h _ (List.mem_toFinset.mpr hx)⟩
  exact ⟨(ht.zero_iff _).mp (hc _ F.B.zero_core),
    fun i hi k hk => (ht.rule_iff hv.free.mem hi hk).mp (hc _ (F.B.pos_mem hi hk))⟩

theorem root_code (hv : F.Hole a v) (hr : v.ring = 0) (hp : d.1 = port a) :
    v.Valid F.B ∧ ∃ b : ℕ → Bool, b 0 = true ∧ state d = state (F.write a v b) := by
  have ht := h.unchorded hv hr
  have hs := h.rules hv hr
  let b := fun i => if i = 0 then true else (F.B.read d).bit i 0
  have eq (i : ℕ) (hi : i ∈ F.B.rings) (k : ℕ) (hk : k < F.B.size i) :
      (F.B.read d).bit i k = (v.marks b).bit i k := by
    rw [hs.bits hv.free hi k hk]
    by_cases he : i = 0
    · subst i
      by_cases hz : v.atRing 0 = 0
      · have h0 := hs.bits hv.free F.B.root _ F.end_lt
        have ho : F.endSlot%2 = 1 := by
          have := F.B.even _ F.B.root
          have := F.B.zero_lt F.B.root
          unfold endSlot; omega
        rw [h.seam] at h0
        simp [Move.marks,Move.bits,hz,Ring.alt,ho] at h0
        simp [Move.marks,b,h0]
      · simp [Move.marks,Move.bits,hz]
    · simp [Move.marks,b,he]
  have hm := ht.equal (F.B.records_write (v.label F.B) (v.marks b)) eq
    (fun i hi => hs.links hv.free hi)
  refine ⟨hs.valid hv.free,b,rfl,?_⟩
  exact congrArg₂ State.mk hp hm

end Matching
end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.Matching.root_code
#print axioms SmithOdd.Short.Geometry.Frame.of_write
