module
public import SmithOdd.HubDirection

/-! Any detached component local to the active region lifts to
a global separating coloring while every open contact stays fixed. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function Tape

variable {n i j k x u : ℕ} {W U Z : Wiring} {s : Bank} {D : ℕ → Prop}
    {B : Address} {d : Bank} {g : Color ℕ} {q : Bool}

def localize (B : Address) (i : ℕ) (g : Color ℕ) (x : ℕ) :=
  if Inside (B i).1 (B i).2 x then g x else false

theorem Entered.localize_respects (h : Entered n D B s W i u) (l : Line n D B d)
    (hf : Respects (s i) (crossed 0 u g false)) :
    Respects W (crossed 0 u (localize B i g) false) := by
  let f := crossed 0 u (localize B i g) false
  have hr := h.view.region i h.active
  have ha := l.span i h.active
  have hu := h.internal
  have he : redirect B i (B i).1 = 0 := by
    simp [redirect,detour,show (B i).1 ≠ (B i).2 by omega]
  have htrack : Tracks W (s i) := by
    intro x hx
    have hh := h.view.store i h.active x hx
    rw [he,local_zero,local_zero] at hh
    exact hh
  have hlocal (x : ℕ) (hx : x ∈ ends (s i)) : f x = crossed 0 u g false x := by
    rcases (hr.span x).mp hx with hx'|hx'
    · simp [f,hx',crossed,localize,hu]
    · have hne : x ≠ 0 := by omega
      simp [f,crossed,hne,update_apply,localize,Inside,hx'.1,hx'.2]
  have hout (x : ℕ) (hx : x ∉ ends (s i)) : f x = false := by
    rw [hr.span] at hx
    simp [f,crossed,localize,show x ≠ 0 by tauto,show ¬ Inside (B i).1 (B i).2 x by tauto,
      show x ≠ u by rintro rfl; tauto]
  have heq (x : ℕ) (hx : x ∈ ends (s i)) : f x = f (partner x W) := by
    rw [htrack _ hx,hlocal _ hx,hlocal _ (endpoints (partner_mem hx)).2]
    exact follow_color hf x
  rintro ⟨x,y⟩ hxy
  change f x = f y
  by_cases hx : x ∈ ends (s i)
  · simpa [partner_of_mem h.view.cover.nodup (Or.inl hxy)] using heq x hx
  by_cases hy : y ∈ ends (s i)
  · simpa [partner_of_mem h.view.cover.nodup (Or.inr hxy)] using (heq y hy).symm
  rw [hout _ hx,hout _ hy]

structure Gap (B : Address) (j x : ℕ) (Z : Wiring) : Prop where
  lower : (B j).1 < x
  upper : x+5 < (B j).2
  bound : ∀ z ∈ ends Z, (B j).1 < z ∧ z ≤ (B j).2

def WireData (n : ℕ) (D : ℕ → Prop) (d : Bank) (j : ℕ) (Z : Wiring) (f : Color ℕ) :=
  f 1 = f 2 ∧ f (n-1) = f 0 ∧ Respects Z f ∧
  ∀ k, D k → k ≠ j → Respects (d k) f

theorem Line.localize_data (l : Line n D B d) (hi : D i) (hg : Gap B i x Z)
    (hz : Respects Z g) (he : g (B i).2 = false) :
    WireData n D d i Z (localize B i g) := by
  have hs := l.span i hi
  refine ⟨?_,?_,?_,?_⟩
  · simp [localize,Inside,show ¬ (B i).1 < 1 by omega,show ¬ (B i).1 < 2 by omega]
  · simp [localize,Inside,show ¬ n-1 < (B i).2 by omega]
  · apply (respects_congr _).mpr hz
    intro y hy
    obtain ⟨hy1,hy2⟩ := hg.bound y hy
    by_cases hh : y = (B i).2
    · simp [localize,hh,Inside,he]
    exact ite_eq_left ⟨hy1,by omega⟩
  · intro k hk hne
    have harr := l.apart k i hk hi hne
    have hsk := l.span k hk
    have hzero (x : ℕ) (hx : x ∈ ends (d k)) : localize B i g x = false := by
      have hh := (l.data k hk).mem_iff.mp hx
      simp only [List.mem_cons,mem_labels,Inside] at hh
      exact ite_eq_right (by unfold Inside; omega)
    intro c hc
    have hm := endpoints (Or.inl hc)
    exact (hzero _ hm.1).trans (hzero _ hm.2).symm

def LocalAnchor (n : ℕ) (D : ℕ → Prop) (d : Bank) (j x u : ℕ) (W Z : Wiring) :=
  ∀ g q, WireData n D d j Z g → Respects W (crossed 0 u g q) →
    Hub.Memory.Filled x g q → ∀ z < n, g z = g 0

theorem Entered.anchored (h : Entered n D B s W i u) (l : Line n D B d)
    (hg : Gap B i x Z) (ha : LocalAnchor n D d i x u W Z) :
    Anchored (B i).1 (B i).2 u x (s i) Z := by
  intro g hc hz h0 hx z h1 h2
  have hs := l.span i h.active
  have low := hg.lower
  have high := hg.upper
  have hf : Hub.Memory.Filled x (localize B i g) false := by
    intro k hk
    simp [Hub.Memory.eight,localize,hx (k-2) (by omega),show ¬ Inside (B i).1 (B i).2 0 by
      simp [Inside]]
  have ht := ha _ _ (l.localize_data h.active hg hz h0) (h.localize_respects l hc) hf z (by omega)
  simpa [localize,Inside,h1,h2] using ht

end SmithOdd.Pairing.Schedule
