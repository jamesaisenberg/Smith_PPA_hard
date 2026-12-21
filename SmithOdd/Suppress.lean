module
public import SmithOdd.RingExit

/-!
A missing leg separates the color imposed by the external wire from the
color of the physical ring vertex. Suppressing the resulting degree-two
vertices gives exactly the exit row, including both adjacent-gap cases.
-/
@[expose] public section
namespace SmithOdd.Ring
open Network

/-- Conditions on the surviving physical ring edges, including the wrap. -/
def Kept (n j : ℕ) (g : ℕ → Bool) : Prop :=
  g (n-1) = g 0 ∧ ∀ i, i+1 < n → forced j i = false → g i = g (i+1)

/-- The external color is prescribed at the present legs only. -/
def Agrees (n j : ℕ) (f g : ℕ → Bool) : Prop :=
  ∀ i, i < n → i ≠ 0 → i ≠ j → g i = f i

/-- The junction through 0 takes the last available color, the one through j takes
the color just to its left. When j = 1 both take the last color. -/
def fill (n j : ℕ) (f : ℕ → Bool) (i : ℕ) : Bool :=
  if i = 0 then (if j = n-1 then f (n-2) else f (n-1)) else if i = j then
    (if j = 1 then f (n-1) else f (j-1)) else f i

theorem fill_agrees (n j : ℕ) (f : ℕ → Bool) : Agrees n j f (fill n j f) := by
  intro i _ hi hj
  simp [fill,hi,hj]

section
variable {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n)

include hn he hj hl
omit hn in
theorem forced_incident : forced j 0 = false ∧ forced j (j-1) = false ∧
    forced j j = false ∧ forced j (n-1) = false := by
  have hh := (twoGaps_iff he (by omega : 0 < j) hl (forced j)).mpr ⟨hj,fun _ _ => rfl⟩
  exact ⟨hh.1,hh.2.2.1,hh.2.2.2.1,hh.2.1⟩

theorem through_paths {f g : ℕ → Bool} (hg : Kept n j g) (ha : Agrees n j f g)
    (u v : ℕ) (h : bridged n j u v) : f u = f v := by
  obtain ⟨hz,hprev,hj',_⟩ := forced_incident he hj hl
  have e0 : g 0 = g 1 := hg.2 0 (by omega) hz
  have ep : g (j-1) = g j := by
    simpa only [show j-1+1 = j by omega] using hg.2 (j-1) (by omega) hprev
  have ew := hg.1
  unfold bridged at h
  split_ifs at h with h1 h2
  · rcases h with ⟨rfl,rfl⟩
    have en := hg.2 j (by omega) hj'
    rw [← ha 2 (by omega) (by omega) (by omega), ← ha (n-1) (by omega) (by omega) (by omega)]
    subst j
    exact en.symm.trans (e0.symm.trans ew.symm)
  · rcases h with ⟨rfl,rfl⟩
    rw [← ha 1 (by omega) (by omega) (by omega), ← ha (n-2) (by omega) (by omega) (by omega)]
    rw [show j-1 = n-2 by omega,h2] at ep
    exact e0.symm.trans (ew.symm.trans ep.symm)
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [← ha 1 (by omega) (by omega) (by omega), ← ha (n-1) (by omega) (by omega) (by omega)]
      exact e0.symm.trans ew.symm
    · rw [← ha (j-1) (by omega) (by omega) (by omega), ← ha (j+1) (by omega) (by omega) (by omega)]
      exact ep.trans (hg.2 _ (by omega) hj')

omit he in
theorem fill_kept {f : ℕ → Bool} (hiw : ∀ u v, intact n j u v → f u = f v) (hb : ∀ u v, bridged n j u v → f u = f v) :
    Kept n j (fill n j f) := by
  have hb' : (j = 1 → f 2 = f (n-1)) ∧ (j = n-1 → f 1 = f (n-2)) ∧
      (1 < j → j < n-1 → f 1 = f (n-1) ∧ f (j-1) = f (j+1)) := by
    refine ⟨fun h => hb _ _ ?_, fun h => hb _ _ ?_, fun h k => ⟨hb _ _ ?_,hb _ _ ?_⟩⟩
    all_goals unfold bridged; split_ifs <;> grind
  constructor
  · unfold fill
    split_ifs <;> grind
  · intro i hi hf
    by_cases hx : i = 0 ∨ i = j ∨ i+1 = j
    · unfold fill
      split_ifs <;> grind
    · rw [fill_agrees n j f i (by omega) (by omega) (by omega), fill_agrees n j f (i+1) hi (by omega) (by omega)]
      exact hiw _ _ ⟨by omega, by omega, by omega, rfl, hi, hf⟩


/-- Existence of physical colors at the missing legs is equivalent to
the two suppressed connections. The two missing leg contacts themselves
are joined by the exterior detour, not by a kept ring edge. -/
theorem physical_iff {V : Type} {loc : ℕ → V} {f : Color V} :
    Uniform n loc (exitRow n j) f ↔
    f (loc 0) = f (loc j) ∧
    ∃ g, Kept n j g ∧ Agrees n j (f ∘ loc) g := by
  constructor
  · intro h
    refine ⟨h 0 j (by omega) hl (Or.inl ⟨rfl,rfl⟩),fill n j (f ∘ loc),
      fill_kept hn hj hl ?_ ?_,fill_agrees _ _ _⟩
    · intro u v hu
      exact h u v (by have := hu.2.2.2.1; omega) hu.2.2.2.2.1 (.inr (.inl hu))
    · intro u v hu
      have hb : u < v ∧ v < n := by
        unfold bridged at hu
        split_ifs at hu <;> omega
      exact h u v hb.1 hb.2 (.inr (.inr hu))
  · rintro ⟨hh,g,hg,ha⟩ u v _ _ (⟨rfl,rfl⟩ | hw | hw)
    · exact hh
    · obtain ⟨hu,huj,hvj,rfl,hv,hf⟩ := hw
      change (f ∘ loc) u = (f ∘ loc) (u+1)
      rw [← ha u (by omega) hu.ne' huj, ← ha _ hv (by omega) hvj]
      exact hg.2 _ hv hf
    · exact through_paths hn he hj hl hg ha _ _ hw

/-- No new component can reside solely in the eliminated vertices. -/
theorem anchored {V : Type} {loc : ℕ → V} {f : Color V} (cf : Constant f) {g : ℕ → Bool}
    (hg : Kept n j g) (ha : Agrees n j (f ∘ loc) g) (i : ℕ) (hi : i < n) (x : V) :
    g i = f x := by
  obtain ⟨hz,hp,_,_⟩ := forced_incident he hj hl
  have ok (k : ℕ) (hk : k < n) (h0 : k ≠ 0) (hk' : k ≠ j) : g k = f x :=
    (ha _ hk h0 hk').trans (cf _ _)
  have h0 : g 0 = f x := by
    by_cases last : j = n-1
    · exact (hg.2 0 (by omega) hz).trans (ok 1 (by omega) (by omega) (by omega))
    · exact hg.1.symm.trans (ok _ (by omega) (by omega) (by omega))
  by_cases h : i = 0
  · exact h ▸ h0
  by_cases k : i = j
  · subst i
    have ep : g (j-1) = g j := by
      simpa only [show j-1+1 = j by omega] using hg.2 (j-1) (by omega) hp
    rw [← ep]
    by_cases h1 : j = 1
    · simpa [h1] using h0
    · exact ok _ (by omega) (by omega) (by omega)
  exact ok i hi h k

end

/-- Connectivity tested without suppressing paths, using independent
variables for internal vertex colors and external end colors. -/
def Physical (n j : ℕ) {V : Type} (loc : ℕ → V) (E : Wires V) : Prop :=
  ∀ f : Color V, ∀ g : ℕ → Bool, Respects E f → f (loc 0) = f (loc j) →
    Kept n j g → Agrees n j (f ∘ loc) g →
      Constant f ∧ ∀ i, i < n → ∀ x, g i = f x

theorem physical_pass {n j : ℕ} {V : Type} {loc : ℕ → V} {E : Wires V}
    (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n) :
    Physical n j loc E ↔ Pass n loc E (exitRow n j) := by
  constructor
  · intro h f hf hu
    obtain ⟨hv,g,hg,ha⟩ := (physical_iff hn he hj hl).mp hu
    exact (h f g hf hv hg ha).1
  · intro h f g hf hv hg ha
    have co := h f hf ((physical_iff hn he hj hl).mpr ⟨hv,g,hg,ha⟩)
    exact ⟨co,anchored hn he hj hl co hg ha⟩

theorem physical_xor {V : Type} [Fintype V] {n j : ℕ} {loc : ℕ → V} {E : Wires V}
    (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1) (hl : j < n) (h : Context n loc E) :
    Physical n j loc E ↔
      ¬ (Pass n loc E (row n (j-1)) ↔ Pass n loc E (row n (j+1))) :=
  (physical_pass hn he hj hl).trans (exit_xor hn he hj hl h)

end SmithOdd.Ring
