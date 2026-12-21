module

public import SmithOdd.Ring

/-! Omitted matchings on any even ring with an internal chord connecting
two odd positions. A chord in the omitted matching leaves two additional
holes to be respected on the cycle. -/
@[expose] public section
namespace SmithOdd.ChordParity
open Ring

structure Layout (n l r : ℕ) : Prop where
  even : n % 2 = 0
  left : l % 2 = 1
  right : r % 2 = 1
  ordered : l < r
  inside : r < n

variable {n l r j : ℕ} {m : ℕ → Bool}

/-- m i is the omission bit of edge (i,i+1), wrapping at n. -/
def Arc (a b : ℕ) (m : ℕ → Bool) : Prop :=
  m a = false ∧ m (b-1) = false ∧ ∀ i, a ≤ i → i+1 < b → m (i+1) = !m i

theorem arc_iff {a b : ℕ} (hab : a < b) : Arc a b m ↔
    (b-a)%2 = 1 ∧ ∀ i, a ≤ i → i < b → m i = alt false (i-a) := by
  constructor
  · rintro ⟨ha,hb,hm⟩
    have h (i : ℕ) (hl : a ≤ i) (hr : i < b) : m i = alt false (i-a) := by
      rw [on_interval m a (b-1) (fun k h1 h2 => hm k h1 (by omega)) i hl (by omega),ha]
    have := (alt_false_iff _).mp ((h (b-1) (by omega) (by omega)).symm.trans hb)
    exact ⟨by omega,h⟩
  · rintro ⟨hp,h⟩
    refine ⟨?_,?_,?_⟩
    · simpa using h a le_rfl hab
    · rw [h (b-1) (by omega) (by omega), alt_false_iff]; omega
    · intro i ha hb
      rw [h (i+1) (by omega) hb,h i ha (by omega),show i+1-a = i-a+1 by omega,alt_succ]

def Gap (i : ℕ) (m : ℕ → Bool) : Prop := m (i-1) = false ∧ m i = false

def Passive (n l r : ℕ) (chordOmitted : Bool) (m : ℕ → Bool) : Prop :=
  if chordOmitted then
    m 0 = (!m (n-1)) ∧ Gap l m ∧ Gap r m ∧
    ∀ i, i+1 < n → i+1 ≠ l → i+1 ≠ r → m (i+1) = !m i
  else Ring.Passive n m

theorem passive_iff (h : Layout n l r) (c : Bool) :
    Passive n l r c m ↔ c = false ∧ ∀ i, i < n → m i = alt (m 0) i := by
  obtain ⟨hn,hl,hr,hlr,hrn⟩ := h
  cases c
  · simpa [Passive] using Ring.passive_iff (by omega : 0 < n) hn m
  · simp only [Passive,ite_true,Bool.true_eq_false,false_and,iff_false]
    rintro ⟨_,⟨_,hl0⟩,⟨hr0,_⟩,hw⟩
    have harc : Arc l r m := ⟨hl0,hr0,fun i hi hi' => hw i (by omega) (by omega) (by omega)⟩
    have := ((arc_iff hlr).mp harc).1
    omega

def Active (n l r j : ℕ) (chordOmitted : Bool) (m : ℕ → Bool) : Prop :=
  if chordOmitted then
    m 0 = false ∧ m (n-1) = false ∧ Gap l m ∧ Gap r m ∧ Gap j m ∧
    ∀ i, i+1 < n → i+1 ≠ l → i+1 ≠ r → i+1 ≠ j → m (i+1) = !m i
  else TwoGaps n j m

def fourForced (l r j i : ℕ) : Bool :=
  if i < l then alt false i else if i < j then alt false (i-l)
  else if i < r then alt false (i-j) else alt false (i-r)

theorem omitted_iff (h : Layout n l r) :
    Active n l r j true m ↔
    l < j ∧ j < r ∧ j%2 = 0 ∧ ∀ i, i < n → m i = fourForced l r j i := by
  obtain ⟨hn,hl,hr,hlr,hrn⟩ := h
  simp only [Active,ite_true,Gap]
  constructor
  · rintro ⟨hz,he,⟨hl0,hl1⟩,⟨hr0,hr1⟩,⟨hj0,hj1⟩,hw⟩
    have hm : l < j ∧ j < r := by
      by_contra hh
      have ha : Arc l r m :=
        ⟨hl1,hr0,fun i hi hi' => hw i (by omega) (by omega) (by omega) (by omega)⟩
      have := ((arc_iff hlr).mp ha).1
      omega
    have a : Arc 0 l m :=
      ⟨hz,hl0,fun i _ hi => hw i (by omega) (by omega) (by omega) (by omega)⟩
    have b : Arc l j m :=
      ⟨hl1,hj0,fun i hi hi' => hw i (by omega) (by omega) (by omega) (by omega)⟩
    have c : Arc j r m :=
      ⟨hj1,hr0,fun i hi hi' => hw i (by omega) (by omega) (by omega) (by omega)⟩
    have d : Arc r n m :=
      ⟨hr1,he,fun i hi hi' => hw i hi' (by omega) (by omega) (by omega)⟩
    have hb := (arc_iff hm.1).mp b
    refine ⟨hm.1,hm.2,by omega,?_⟩
    intro i hi
    unfold fourForced
    split_ifs
    · simpa using ((arc_iff (by omega : 0 < l)).mp a).2 i (by omega) (by omega)
    · exact hb.2 i (by omega) (by omega)
    · exact ((arc_iff hm.2).mp c).2 i (by omega) (by omega)
    · exact ((arc_iff hrn).mp d).2 i (by omega) hi
  · rintro ⟨hlj,hjr',hj,hf⟩
    have a : Arc 0 l m := by
      apply (arc_iff (by omega : 0 < l)).mpr
      refine ⟨by omega,fun i _ hi => ?_⟩
      simp [hf i (by omega),fourForced,hi]
    have b : Arc l j m := by
      apply (arc_iff hlj).mpr
      refine ⟨by omega,fun i hi hi' => ?_⟩
      simp [hf i (by omega),fourForced,hi',Nat.not_lt.mpr hi]
    have c : Arc j r m := by
      apply (arc_iff hjr').mpr
      refine ⟨by omega,fun i hi hi' => ?_⟩
      simp [hf i (by omega),fourForced,hi',Nat.not_lt.mpr hi,show ¬ i < l by omega]
    have d : Arc r n m := by
      apply (arc_iff hrn).mpr
      refine ⟨by omega,fun i hi hi' => ?_⟩
      simp [hf i hi',fourForced,Nat.not_lt.mpr hi,show ¬ i < l by omega,show ¬ i < j by omega]
    refine ⟨a.1,d.2.1,⟨a.2.1,b.1⟩,⟨c.2.1,d.1⟩,⟨b.2.1,c.1⟩,?_⟩
    intro i hi il ir ij
    by_cases h₁ : i+1 < l
    · exact a.2.2 i (by omega) h₁
    by_cases h₂ : i+1 < j
    · exact b.2.2 i (by omega) h₂
    by_cases h₃ : i+1 < r
    · exact c.2.2 i (by omega) h₃
    exact d.2.2 i (by omega) hi

/-- Physical exits exclude both chord ends, which have no external legs. -/
def Exit (n l r j : ℕ) (c : Bool) (m : ℕ → Bool) : Prop :=
  0 < j ∧ j < n ∧ j ≠ l ∧ j ≠ r ∧ Active n l r j c m

theorem active_iff (h : Layout n l r) (c : Bool) :
    Exit n l r j c m ↔
    if c then l < j ∧ j < r ∧ j%2 = 0 ∧ ∀ i, i < n → m i = fourForced l r j i
    else 0 < j ∧ j < n ∧ j ≠ l ∧ j ≠ r ∧ j%2 = 1 ∧ ∀ i, i < n → m i = forced j i := by
  cases c
  · simp only [Exit, Active, Bool.false_eq_true, ite_false]
    refine and_congr_right fun hj => and_congr_right fun hjn => ?_
    rw [twoGaps_iff h.even hj hjn]
  · simp only [Exit,ite_true,omitted_iff h]
    have := h.inside
    constructor
    · exact fun ⟨_,_,_,_,ha⟩ => ha
    · exact fun ha => ⟨by omega, by omega, by omega, by omega, ha⟩

/-- The chord bit as well as the cycle matching is forced by the leg. -/
theorem unique (h : Layout n l r) {c c' : Bool} {m' : ℕ → Bool}
    (ha : Exit n l r j c m) (hb : Exit n l r j c' m') :
    c = c' ∧ ∀ i, i < n → m i = m' i := by
  rw [active_iff h] at ha hb
  cases c <;> cases c' <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ha hb
  · exact ⟨rfl, fun i hi => (ha.2.2.2.2.2 i hi).trans (hb.2.2.2.2.2 i hi).symm⟩
  · omega
  · omega
  · exact ⟨rfl, fun i hi => (ha.2.2.2 i hi).trans (hb.2.2.2 i hi).symm⟩

/-- s and t count six-position switches inserted on the two sides. -/
theorem expanded (s t : ℕ) : Layout (16+6*s+6*t) (1+6*s) (7+6*s) :=
  ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem even_exits (s t : ℕ) :
    (∃ w, Exit (16+6*s+6*t) (1+6*s) (7+6*s) j true w) ↔
    j = 2+6*s ∨ j = 4+6*s ∨ j = 6+6*s := by
  simp only [active_iff (expanded s t),ite_true]
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨fourForced _ _ _, by omega, by omega, by omega,fun _ _ => rfl⟩

end SmithOdd.ChordParity
