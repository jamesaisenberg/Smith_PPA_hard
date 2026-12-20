module
public import SmithOdd.HubMarks

/-! An omitted matching is precisely a system of horizontal alternation
rules with gaps at the exposed vertex and both ends of every omitted link. -/
@[expose] public section

namespace SmithOdd.Hub
open Cslib.Complexity

def Covered (m : ℕ → ℕ → Prop) (a x : ℕ) : Prop :=
  (x = a → ∀ y, ¬m x y) ∧ (x ≠ a → ∃! y, m x y)

private theorem covered_iff {m : ℕ → ℕ → Prop} {a x p q : ℕ} {G : Prop}
    (hne : p ≠ q)
    (hex : (∃ y, m x y ∧ y ≠ p ∧ y ≠ q) ↔ G)
    (hun : ∀ y, m x y → y ≠ p → y ≠ q → ∀ z, m x z → z ≠ p → z ≠ q → y = z)
    (hfree : x = a → ¬G) :
    Covered m a x ↔ ((x = a ∨ G) → ¬m x p ∧ ¬m x q) ∧
      (¬(x = a ∨ G) → (m x q ↔ ¬m x p)) := by
  constructor
  · intro h
    constructor
    · rintro (ha|hg)
      · exact ⟨h.1 ha _,h.1 ha _⟩
      · obtain ⟨y,hy,hp,hq⟩ := hex.mpr hg
        have hu := h.2 (fun he => hfree he hg)
        exact ⟨fun hh => hp (hu.unique hy hh),fun hh => hq (hu.unique hy hh)⟩
    · intro hn
      have hu := h.2 (fun he => hn (Or.inl he))
      refine ⟨fun hq hp => hne (hu.unique hp hq),?_⟩
      intro hp
      obtain ⟨y,hy,_⟩ := hu
      by_cases h : y = q
      · exact h ▸ hy
      · exact (hn (Or.inr (hex.mp ⟨y,hy,fun e => hp (e ▸ hy),h⟩))).elim
  · rintro ⟨h0,h1⟩
    constructor
    · intro ha y hy
      obtain ⟨hp,hq⟩ := h0 (Or.inl ha)
      exact hfree ha (hex.mp ⟨y,hy,fun e => hp (e ▸ hy),fun e => hq (e ▸ hy)⟩)
    · intro ha
      by_cases hg : G
      · obtain ⟨p0,q0⟩ := h0 (Or.inr hg)
        obtain ⟨y,hy,hp,hq⟩ := hex.mpr hg
        exact ⟨y,hy,fun z hz => (hun y hy hp hq z hz (fun e => p0 (e ▸ hz))
          (fun e => q0 (e ▸ hz))).symm⟩
      · have ht := h1 (not_or.mpr ⟨ha,hg⟩)
        by_cases hp : m x p
        · exact ⟨p,hp,fun z hz => by_contra fun hn =>
            hg (hex.mp ⟨z,hz,hn,fun e => (ht.mp (e ▸ hz)) hp⟩)⟩
        · exact ⟨q,ht.mpr hp,fun z hz => by_contra fun hn =>
            hg (hex.mp ⟨z,hz,fun e => hp (e ▸ hz),hn⟩)⟩

namespace Board

variable (B : Board)

def Vertical (t : Marks) (i k : ℕ) : Prop :=
  (k = 0 ∧ t.link i = true) ∨ (i = 0 ∧ k ∈ B.children ∧ t.link k = true)

def Gap (a : ℕ) (t : Marks) (i k : ℕ) : Prop :=
  B.pos i k = a ∨ B.Vertical t i k

def Rule (a : ℕ) (t : Marks) (i k : ℕ) : Prop :=
  (B.Gap a t i k → t.bit i k = false ∧ t.bit i (B.prev i k) = false) ∧
  (¬B.Gap a t i k → t.bit i k = !(t.bit i (B.prev i k)))

def Rules (a : ℕ) (t : Marks) : Prop :=
  (t.link 0 = true ↔ a ≠ 0) ∧ ∀ i ∈ B.rings, ∀ k < B.size i, B.Rule a t i k

variable {B} {t : Marks} {m : ℕ → ℕ → Prop} {a i k : ℕ}

theorem Records.zero_iff (h : B.Records t m) (a : ℕ) :
    Covered m a 0 ↔ (t.link 0 = true ↔ a ≠ 0) := by
  have hm : m 0 (B.pos 0 0) ↔ t.link 0 = true := h.vert _ B.root
  have he (y : ℕ) (hy : m 0 y) : y = B.pos 0 0 := (B.zero_adj _).mp (h.internal hy)
  constructor
  · intro hc
    refine ⟨fun hh hn => hc.1 hn.symm _ (hm.mpr hh),?_⟩
    intro hn
    obtain ⟨y,hy,_⟩ := hc.2 (Ne.symm hn)
    exact hm.mp (he y hy ▸ hy)
  · intro h0
    exact ⟨fun ha y hy => h0.mp (hm.mp (he y hy ▸ hy)) ha.symm,
      fun ha => ⟨_,hm.mpr (h0.mpr (Ne.symm ha)),he⟩⟩

theorem Records.extra (h : B.Records t m) (hi : i ∈ B.rings) (hk : k < B.size i)
    {y : ℕ} (hy : m (B.pos i k) y) (hp : y ≠ B.pos i (B.prev i k))
    (hq : y ≠ B.pos i (B.next i k)) :
    (k = 0 ∧ y = B.parent i ∧ t.link i = true) ∨
      (i = 0 ∧ k ∈ B.children ∧ y = B.pos k 0 ∧ t.link k = true) := by
  rcases (((B.pos_adj hi hk y).mp (h.internal hy)).resolve_left hp).resolve_left hq with
    ⟨rfl,rfl⟩|⟨rfl,hc,rfl⟩
  · exact Or.inl ⟨rfl,rfl,(h.vert _ hi).mp (h.symm hy)⟩
  · have he : B.parent k = B.pos 0 k := ite_eq_right (B.child_ne hc)
    exact Or.inr ⟨rfl,hc,rfl,(h.vert _ (B.child hc)).mp (he.symm ▸ hy)⟩

theorem Records.extra_iff (h : B.Records t m) (hi : i ∈ B.rings) (hk : k < B.size i) :
    (∃ y, m (B.pos i k) y ∧ y ≠ B.pos i (B.prev i k) ∧ y ≠ B.pos i (B.next i k)) ↔
      B.Vertical t i k := by
  constructor
  · rintro ⟨y,hy,hp,hq⟩
    exact (h.extra hi hk hy hp hq).imp (fun he => ⟨he.1,he.2.2⟩)
      (fun he => ⟨he.1,he.2.1,he.2.2.2⟩)
  · rintro (⟨rfl,hv⟩|⟨rfl,hc,hv⟩)
    · exact ⟨_,h.symm ((h.vert _ hi).mpr hv),(B.parent_out hi (B.prev_lt hk)).symm,
        (B.parent_out hi (B.next_lt hk)).symm⟩
    · have he : B.parent k = B.pos 0 k := ite_eq_right (B.child_ne hc)
      exact ⟨_,he ▸ (h.vert _ (B.child hc)).mpr hv,(B.entry_out hc (B.prev_lt hk)).symm,
        (B.entry_out hc (B.next_lt hk)).symm⟩

private theorem flip_iff (b c : Bool) : (b = true ↔ ¬ c = true) ↔ b = !c := by
  cases b <;> cases c <;> decide

theorem Records.rule_iff (h : B.Records t m) (ha : a ∈ B.free)
    (hi : i ∈ B.rings) (hk : k < B.size i) :
    Covered m a (B.pos i k) ↔ B.Rule a t i k := by
  have hp : m (B.pos i k) (B.pos i (B.prev i k)) ↔ t.bit i (B.prev i k) = true := by
    have hm := h.horiz _ hi _ (B.prev_lt hk)
    rw [B.next_prev hk] at hm
    exact Iff.trans ⟨h.symm,h.symm⟩ hm
  refine (covered_iff (B.distinct hi hk).2.2 (h.extra_iff hi hk) ?_ ?_).trans ?_
  · intro y hy hp hq z hz hu hv
    have he := h.extra hi hk hy hp hq
    have he' := h.extra hi hk hz hu hv
    have hn : 0 ∉ B.children := fun hc => B.child_ne hc rfl
    grind
  · intro he
    have hf := (B.pos_free hi hk).mp (he.symm ▸ ha)
    unfold Vertical
    tauto
  · unfold Rule Gap
    rw [hp,h.horiz _ hi _ hk,flip_iff]
    simp only [Bool.not_eq_true]
    exact and_congr (imp_congr_right fun _ => and_comm) Iff.rfl

end Board

namespace Paired

variable {P : Paired} {t : Marks} {m : ℕ → ℕ → Prop} {a : ℕ}

theorem rules_iff (ha : a ∈ P.B.free) (h : P.B.Records t m) :
    P.wiring.layout.MatchingExcept m a ↔ P.B.Rules a t := by
  constructor
  · intro hm
    have hc (x : ℕ) (hx : x ∈ P.B.core.vertices) : Covered m a x :=
      ⟨fun e => e.symm ▸ hm.uncovered,hm.cover x (P.layout_core.mpr hx)⟩
    exact ⟨(h.zero_iff _).mp (hc _ P.B.zero_core),
      fun i hi k hk => (h.rule_iff ha hi hk).mp (hc _ (P.B.pos_mem hi hk))⟩
  · intro hr
    have hc (x : ℕ) (hx : x ∈ P.B.core.vertices) : Covered m a x := by
      rcases (P.B.mem_core _).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
      · exact (h.zero_iff _).mpr hr.1
      · exact (h.rule_iff ha hi hk).mpr (hr.2 i hi k hk)
    refine ⟨?_,h.symm,(hc _ (P.B.free_core ha)).1 rfl,
      fun x hx => (hc x (P.layout_core.mp hx)).2⟩
    intro x y he
    obtain ⟨hx,hy⟩ := h.endpoints he
    exact ⟨P.layout_core.mpr hx,P.layout_core.mpr hy,(P.layout_adj hx hy).mpr (h.internal he)⟩

end Paired
end SmithOdd.Hub
