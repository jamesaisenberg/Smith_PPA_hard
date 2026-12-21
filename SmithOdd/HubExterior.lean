module
public import SmithOdd.HubMode

/-! Simultaneous suppression of all the physical rings. A free exit
replaces its own leg by a detour through the entry. In a child exit the
two virtual ring pairs concatenate across the omitted parent link. -/
@[expose] public section

namespace SmithOdd.Hub
open SmithOdd.Ring

namespace Board

variable {B : Board} {d : Move} {b : ℕ → Bool}

theorem realize (B : Board) (c : Bool) (g : ℕ → ℕ → Bool) :
    ∃ f : ℕ → Bool, f 0 = c ∧ ∀ i ∈ B.rings, ∀ k < B.size i, f (B.pos i k) = g i k := by
  classical
  let hot := fun x => ∃ i ∈ B.rings, ∃ k < B.size i, B.pos i k = x ∧ g i k = true
  refine ⟨fun x => if x = 0 then c else decide (hot x),by simp,?_⟩
  intro i hi k hk
  simp only [B.pos_ne,ite_false]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,l,hl,he,h⟩
    obtain ⟨rfl,rfl⟩ := (B.pos_eq hj hl hi hk).mp he
    exact h
  · exact fun h => ⟨i,hi,k,hk,rfl,h⟩

/-- Satisfaction of all horizontal edges of the physical rings. -/
def Interior (B : Board) (d : Move) (b : ℕ → Bool) (g : ℕ → Bool) :=
  ∀ i ∈ B.rings, Mode.OnRing (B.size i) (d.atRing i) (b i) (g ∘ B.pos i)

/-- Exterior color f and physical color g agree away from the gaps. -/
structure Compatible (B : Board) (d : Move) (f g : ℕ → Bool) : Prop where
  zero : g 0 = f 0
  fits : ∀ i ∈ B.rings, Mode.Fits (B.size i) (d.atRing i) (f ∘ B.pos i) (g ∘ B.pos i)

theorem gap_iff (hd : d.Valid B) (b : ℕ → Bool) {i k : ℕ} (hi : i ∈ B.rings)
    (hk : k < B.size i) :
    B.Gap (d.label B) (d.marks b) i k ↔ d.atRing i ≠ 0 ∧ (k = 0 ∨ k = d.atRing i) := by
  by_cases h : k = 0
  · subst k
    rw [gap_zero hd.1.mem hi]
    simp [Move.marks]
  have he : B.Gap (d.label B) (d.marks b) i k ↔ k = d.atRing i := by
    rcases B.mem_rings.mp hi with rfl|hc
    · exact root_gap hd.1 (fun _ _ => decide_eq_true_iff) _ (Nat.pos_of_ne_zero h) hk
    · exact child_gap hd.1 hc _ (Nat.pos_of_ne_zero h) hk
  rw [he]
  grind

theorem interior_iff (hd : d.Valid B) (b : ℕ → Bool) (f : ℕ → Bool) :
    (∀ i ∈ B.rings, Uniform (B.size i) (B.pos i)
        (Mode.rowAt (B.size i) (d.atRing i) (b i)) f) ↔
      ∃ g, B.Interior d b g ∧ B.Compatible d f g := by
  have hrow (i : ℕ) (hi : i ∈ B.rings) :
      Uniform (B.size i) (B.pos i) (Mode.rowAt (B.size i) (d.atRing i) (b i)) f ↔
        ∃ g, Mode.OnRing (B.size i) (d.atRing i) (b i) g ∧
          Mode.Fits (B.size i) (d.atRing i) (f ∘ B.pos i) g :=
    Mode.physical_iff (f := f ∘ B.pos i) (B.long _ hi) (B.even _ hi)
      (or_iff_not_imp_left.mpr (hd.odd _)) (hd.1.bound hi)
  constructor
  · intro h
    have he (i : ℕ) : ∃ g, i ∈ B.rings →
        Mode.OnRing (B.size i) (d.atRing i) (b i) g ∧
          Mode.Fits (B.size i) (d.atRing i) (f ∘ B.pos i) g := by
      by_cases hi : i ∈ B.rings
      · obtain ⟨g,hg⟩ := (hrow i hi).mp (h i hi)
        exact ⟨g,fun _ => hg⟩
      · exact ⟨fun _ => false,fun hh => (hi hh).elim⟩
    choose g hg using he
    obtain ⟨t,ht0,ht⟩ := B.realize (f 0) g
    refine ⟨t,?_,ht0,?_⟩
    · intro i hi k hk hf
      change t (B.pos i k) = t (B.pos i (B.next i k))
      rw [ht i hi k hk, ht i hi _ (B.next_lt hk)]
      exact (hg i hi).1 k hk hf
    · intro i hi
      refine ⟨(hg i hi).2.1,?_⟩
      intro k hk hn
      rw [Function.comp_apply,ht i hi k hk]
      exact (hg i hi).2.2 k hk hn
  · rintro ⟨g,hg,ha⟩ i hi
    exact (hrow _ hi).mpr ⟨_,hg _ hi,ha.fits _ hi⟩

/-- Every undisturbed position agrees with its physical color. -/
theorem Compatible.agree {f g : ℕ → Bool} (h : B.Compatible d f g) (hd : d.Valid B)
    {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i)
    (hn : ¬B.Gap (d.label B) (d.marks b) i k) : g (B.pos i k) = f (B.pos i k) :=
  (h.fits _ hi).2 _ hk (mt (gap_iff hd b hi hk).mpr hn)

theorem Compatible.free {f g : ℕ → Bool} (h : B.Compatible d f g) (hd : d.Valid B)
    {x : ℕ} (hx : x ∈ B.free) (hn : x ≠ d.label B) : g x = f x := by
  rcases (B.mem_core _).mp (B.free_core hx) with rfl|⟨i,hi,k,hk,rfl⟩
  · exact h.zero
  obtain ⟨hk0,hh⟩ := (B.pos_free hi hk).mp hx
  exact h.agree (b := fun _ => false) hd hi hk (by unfold Gap Vertical; tauto)

theorem Compatible.parent {f g : ℕ → Bool} (h : B.Compatible d f g) (hd : d.Valid B)
    {i : ℕ} (hi : i ∈ B.rings) (hz : d.atRing i = 0) : g (B.parent i) = f (B.parent i) := by
  rcases B.mem_rings.mp hi with rfl|hi
  · exact h.zero
  rw [Board.parent,ite_eq_right (B.child_ne hi)]
  apply (h.fits _ B.root).2 _ (B.bound _ hi)
  have he := B.child_ne hi
  have hc := hd.1.2.2.2
  have hz0 := hd.1.2.2.1
  unfold Move.atRing at *
  grind

theorem Compatible.active {f g : ℕ → Bool} (h : B.Compatible d f g)
    (hv : ∀ i ∈ B.rings, f (B.parent i) = f (B.pos i 0))
    {i : ℕ} (hi : i ∈ B.rings) (hn : d.atRing i ≠ 0) : f (B.pos i 0) = f 0 := by
  have h0 : f (B.pos 0 0) = f 0 := (hv _ B.root).symm
  rcases B.mem_rings.mp hi with rfl|hc
  · exact h0
  have hne := B.child_ne hc
  have hr : d.atRing 0 = i := by unfold Move.atRing at *; grind
  have he : f (B.pos 0 0) = f (B.pos 0 (d.atRing 0)) :=
    (h.fits _ B.root).1 (hr.symm ▸ hne)
  rw [hr] at he
  rw [← hv _ (B.child hc),Board.parent,ite_eq_right hne,← he,h0]

theorem Compatible.exit {f g : ℕ → Bool} (h : B.Compatible d f g) (hd : d.Valid B)
    (hv : ∀ i ∈ B.rings, f (B.parent i) = f (B.pos i 0)) : f (d.label B) = f 0 := by
  unfold Move.label
  split
  · rfl
  · rename_i hne
    have he : d.atRing d.ring ≠ 0 := by simp [Move.atRing,hne]
    have hh : f (B.pos d.ring 0) = f (B.pos d.ring (d.atRing d.ring)) :=
      (h.fits _ hd.1.1).1 he
    simp only [Move.atRing,ite_true] at hh
    exact hh.symm.trans (h.active hv hd.1.1 he)

/-- Set the exterior colors of all gaps to the shared detour color.
Every other exterior slot retains the physical color. -/
theorem to_outer (hd : d.Valid B) (g : ℕ → Bool) :
    ∃ f, B.Compatible d f g ∧
      ∀ i ∈ B.rings, d.atRing i ≠ 0 → f (B.pos i 0) = f 0 := by
  let c := fun i k => if d.atRing i ≠ 0 ∧ (k = 0 ∨ k = d.atRing i) then g 0 else g (B.pos i k)
  obtain ⟨f,hf,he⟩ := B.realize (g 0) c
  refine ⟨f,⟨hf.symm,?_⟩,?_⟩
  · intro i hi
    constructor
    · intro hn
      simp only [Function.comp_apply,he i hi _ (B.zero_lt hi),he i hi _ (hd.1.bound hi)]
      simp [c,hn]
    · intro k hk hn
      simp only [Function.comp_apply,he i hi _ hk,c,ite_eq_right hn]
  · intro i hi hn
    rw [he i hi _ (B.zero_lt hi),hf]
    simp [c,hn]

end Board

namespace Paired

variable {P : Paired} {d : Move} {b : ℕ → Bool} {f g : ℕ → Bool}

/-- The compressed network on all declared core labels. All original
wires and every parent link are present, including at an active ring. -/
structure Exterior (P : Paired) (d : Move) (b : ℕ → Bool) (f : ℕ → Bool) : Prop where
  ring : ∀ i ∈ P.B.rings, Uniform (P.B.size i) (P.B.pos i)
    (Mode.rowAt (P.B.size i) (d.atRing i) (b i)) f
  links : ∀ i ∈ P.B.rings, f (P.B.parent i) = f (P.B.pos i 0)
  wires : ∀ x ∈ P.B.free, f x = f (P.mate x)

def Outside (P : Paired) (d : Move) (b : ℕ → Bool) :=
  ∀ f, P.Exterior d b f →
    ∀ x ∈ P.B.core.vertices, ∀ y ∈ P.B.core.vertices, f x = f y

private theorem wire_end (hd : d.Valid P.B) (h : P.B.Compatible d f g)
    (hv : ∀ i ∈ P.B.rings, f (P.B.parent i) = f (P.B.pos i 0))
    {x : ℕ} (hx : x ∈ P.B.free) : g (endAt (d.label P.B) x) = f x := by
  unfold endAt
  split
  · subst x
    exact h.zero.trans (h.exit hd hv).symm
  · exact h.free hd hx (by assumption)

theorem Exterior.realize (hd : d.Valid P.B) (he : P.Exterior d b f) :
    ∃ g, P.Respects (d.label P.B) (d.marks b) g ∧ P.B.Compatible d f g := by
  obtain ⟨g,hg,h⟩ := (Board.interior_iff hd b f).mp he.ring
  refine ⟨g,⟨hg,?_,?_⟩,h⟩
  · intro i hi hz
    have h0 : d.atRing i = 0 := by simpa [Move.marks] using hz
    have ha : g (P.B.pos i 0) = f (P.B.pos i 0) :=
      (h.fits i hi).2 0 (P.B.zero_lt hi) (by simp [h0])
    rw [h.parent hd hi h0,he.links i hi,ha]
  · intro x hx
    rw [wire_end hd h he.links hx,wire_end hd h he.links (P.closed _ hx),he.wires _ hx]

theorem Respects.project (hd : d.Valid P.B)
    (hs : P.Respects (d.label P.B) (d.marks b) g) :
    ∃ f, P.Exterior d b f ∧ P.B.Compatible d f g := by
  obtain ⟨f,h,h0⟩ := Board.to_outer hd g
  have hv (i : ℕ) (hi : i ∈ P.B.rings) : f (P.B.parent i) = f (P.B.pos i 0) := by
    by_cases hz : d.atRing i = 0
    · have ha : g (P.B.pos i 0) = f (P.B.pos i 0) :=
        (h.fits i hi).2 0 (P.B.zero_lt hi) (by simp [hz])
      rw [← h.parent hd hi hz,← ha]
      exact hs.vert _ hi (by simp [Move.marks,hz])
    · rw [h0 _ hi hz]
      rcases P.B.mem_rings.mp hi with rfl|hc
      · rfl
      have hne := P.B.child_ne hc
      have hr : d.atRing 0 = i := by unfold Move.atRing at *; grind
      have hh : f (P.B.pos 0 0) = f (P.B.pos 0 (d.atRing 0)) :=
        (h.fits _ P.B.root).1 (hr.symm ▸ hne)
      rw [hr] at hh
      rw [Board.parent,ite_eq_right hne,← hh]
      exact h0 _ P.B.root (hr.symm ▸ hne)
  refine ⟨f,⟨(Board.interior_iff hd b f).mpr ⟨g,hs.horiz,h⟩,hv,?_⟩,h⟩
  intro x hx
  rw [← wire_end hd h hv hx,← wire_end hd h hv (P.closed _ hx)]
  exact hs.wires _ hx

theorem accepts_outside (hd : d.Valid P.B) : P.Accepts d b ↔ P.Outside d b := by
  constructor
  · intro h f he
    obtain ⟨g,hg,ha⟩ := he.realize hd
    have aux (x : ℕ) (hx : x ∈ P.B.core.vertices) : f x = f 0 := by
      rcases (P.B.mem_core x).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
      · rfl
      by_cases hn : d.atRing i ≠ 0 ∧ (k = 0 ∨ k = d.atRing i)
      · rcases hn with ⟨hn,rfl|rfl⟩
        · exact ha.active he.links hi hn
        · exact ((ha.fits _ hi).1 hn).symm.trans (ha.active he.links hi hn)
      · have heq : g (P.B.pos i k) = f (P.B.pos i k) := (ha.fits _ hi).2 _ hk hn
        exact heq.symm.trans ((h g hg _ hx _ P.B.zero_core).trans ha.zero)
    exact fun x hx y hy => (aux x hx).trans (aux y hy).symm
  · intro h g hg
    obtain ⟨f,hf,ha⟩ := hg.project hd
    have aux (x : ℕ) (hx : x ∈ P.B.core.vertices) : g x = f 0 := by
      rcases (P.B.mem_core x).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
      · exact ha.zero
      exact Mode.anchored (P.B.long _ hi) (P.B.even _ hi)
        (or_iff_not_imp_left.mpr (hd.odd i)) (hd.1.bound hi)
        (b := b i) (g := g ∘ P.B.pos i) (hg.horiz i hi) (ha.fits i hi)
        (fun _ hk => h f hf _ (P.B.pos_mem hi hk) _ P.B.zero_core) _ hk
    exact fun x hx y hy => (aux x hx).trans (aux y hy).symm

end Paired
end SmithOdd.Hub
