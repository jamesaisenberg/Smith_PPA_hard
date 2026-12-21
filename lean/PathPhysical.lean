import OddPath

/-!
Endpoint and internal-hole analysis for the actual retained path edges.
Only the entry and marker links outside the path are suppressed.
-/
namespace SmithOdd.OddPath
open Network Tape
set_option maxHeartbeats 1200000
variable {V : Type} {p : V} {m j k : ℕ} {f : Color V} {g q : Color ℕ}

def T (m : ℕ) := 2*m+2

/-- q is a coloring of physical path vertices. The lost socket at j
is redirected to 0. At the far end, loop = true chooses the return wire
and loop = false chooses the pivot. The former closes a detached cycle. -/
def Routed (m j : ℕ) (loop : Bool) (b : Bool) (g q : Color ℕ) : Prop :=
  (q 0 = if j = T m ∧ loop then q 0 else q (T m)) ∧
  (b = if j = T m ∧ !loop then q 0 else q (T m)) ∧
  (∀ i ≤ 2*m, g i = if i+1 = j then q 0 else q (i+1)) ∧
  ∀ i < T m, omitEdge j i = false → q i = q (i+1)

/-- Each retained edge, grouped by the unique index of the cut it bridges. -/
def Line (m j : ℕ) (q : Color ℕ) : Prop :=
  (j = 0 → q 0 = q 1) ∧ (j = T m → q (2*m+1) = q (T m)) ∧
  ∀ i < m, (2*i+1 < j → q (2*i+1) = q (2*i+2)) ∧
    (j ≤ 2*i+2 → q (2*i+2) = q (2*i+3))

theorem line_iff (hj : j ≤ T m) (q : Color ℕ) :
    (∀ i < T m, omitEdge j i = false → q i = q (i+1)) ↔ Line m j q := by
  unfold Line T omitEdge at *
  constructor
  · intro h
    refine ⟨fun e => h 0 (by omega) ?_,fun e => h (2*m+1) (by omega) ?_,
      fun i hi => ⟨fun he => h (2*i+1) (by omega) ?_,fun he => h (2*i+2) (by omega) ?_⟩⟩ <;>
      split_ifs <;> (try simp) <;> omega
  · rintro ⟨hl,hr,h⟩ i hi he
    split_ifs at he <;> simp at he
    · by_cases far : i = 2*m+1
      · subst i; exact hr (by omega)
      obtain ⟨k,rfl⟩ : ∃ k, i = 2*k+1 := ⟨i/2,by omega⟩
      exact (h k (by omega)).1 (by omega)
    · by_cases first : i = 0
      · subst i; exact hl (by omega)
      obtain ⟨k,rfl⟩ : ∃ k, i = 2*k+2 := ⟨(i-2)/2,by omega⟩
      exact (h k (by omega)).2 (by omega)

/-- For good choices, the ends of the path have pivot color. -/
theorem route_iff (hj : j ≤ T m) (b : Bool) :
    Routed m j false b g q ↔
    q 0 = b ∧ q (T m) = b ∧ (∀ i ≤ 2*m, g i = if i+1 = j then b else q (i+1)) ∧
    Line m j q := by
  unfold Routed
  rw [line_iff hj]
  simp only [Bool.false_eq_true,and_false,ite_false,Bool.not_false, and_true]
  by_cases e : j = T m <;> simp only [e,ite_true,ite_false] <;> grind

def fill (m j : ℕ) (b : Bool) (g : Color ℕ) (i : ℕ) : Bool :=
  if i = 0 ∨ i = T m then b else if i = j then g (i-2) else g (i-1)

theorem lift_zero (f : Color V) (g : Color ℕ) :
    Row p m 0 f g ↔ ∃ q, Routed m 0 false (f p) g q := by
  simp only [route_iff (show 0 ≤ T m by omega),Row,Line,T,Nat.mul_zero,Nat.not_lt_zero,
    ↓reduceIte,Nat.succ_ne_zero, false_implies,true_implies, true_and,
    Nat.zero_le,Nat.zero_ne_add_one]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨fill m 0 (f p) g,?_,?_,?_,?_,?_⟩
    · simp [fill]
    · simp [fill,T]
    · intro i hi
      unfold fill T
      split_ifs <;> try omega
      all_goals simp_all
    · simp [fill,T,h0]
    · intro i hi
      unfold fill T
      split_ifs <;> try omega
      all_goals simp_all
      omega
  · rintro ⟨u,h0,_,hx,he,h⟩
    constructor
    · rw [hx _ (by omega)]; exact he.symm.trans h0
    · intro i hi
      rw [hx _ (by omega),hx _ (by omega)]
      exact h i hi

private theorem inside (b : Bool) (g : Color ℕ) {i : ℕ} (hi : i ≤ 2*m) (hne : i+1 ≠ j) :
    fill m j b g (i+1) = g i := by
  simp [fill, T,hne,show i ≠ 2*m+1 by omega]

theorem lift_last (f : Color V) (g : Color ℕ) :
    Row p m m f g ↔ ∃ q, Routed m (T m) false (f p) g q := by
  simp only [route_iff le_rfl,Row,Line]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨fill m (T m) (f p) g,by simp [fill],by simp [fill],?_,?_,?_,?_⟩
    · intro i hi
      have e : i+1 ≠ T m := by unfold T; omega
      rw [ite_eq_right e,inside _ _ hi e]
    · unfold T; omega
    · intro _
      simp [fill,T,h0]
    · intro i hi
      have e : 2*i+1 ≠ T m := by unfold T; omega
      have d : 2*i+2 ≠ T m := by unfold T; omega
      refine ⟨fun _ => ?_,fun _ => by unfold T at *; omega⟩
      rw [inside _ _ (by omega) e,inside _ _ (by omega) d]
      simpa [hi] using h i hi
  · rintro ⟨u,_,ht,hx,_,he,h⟩
    have e (i : ℕ) (hi : i ≤ 2*m) : g i = u (i+1) := by
      rw [hx i hi,ite_eq_right (show i+1 ≠ T m by unfold T; omega)]
    refine ⟨(e _ le_rfl).trans ((he trivial).trans ht),fun i hi => ?_⟩
    rw [ite_eq_left hi,e _ (by omega),e _ (by omega)]
    exact (h i hi).1 (by unfold T; omega)

theorem lift_middle (hk : k < m) (f : Color V) (g : Color ℕ) :
    Hole p m k f g ↔ ∃ q, Routed m (2*k+2) false (f p) g q := by
  simp only [route_iff (show 2*k+2 ≤ T m by unfold T; omega),Hole,Rest,Line]
  constructor
  · rintro ⟨hp,hg,hl,hr⟩
    refine ⟨fill m (2*k+2) (f p) g,by simp [fill],by simp [fill],?_,?_,?_,?_⟩
    · intro i hi
      split
      · obtain rfl : i = 2*k+1 := by omega
        exact hp.symm
      · exact (inside _ _ hi (by omega)).symm
    · omega
    · unfold T; omega
    · intro i hi
      by_cases e : i = k
      · subst i
        have hm : fill m (2*k+2) (f p) g (2*k+2) = g (2*k) := by
          simp [fill,T,show k ≠ m by omega]
        rw [hm,inside _ _ (by omega) (show 2*k+1 ≠ 2*k+2 by omega),
          inside _ _ (by omega) (show 2*k+3 ≠ 2*k+2 by omega)]
        exact ⟨fun _ => rfl,fun _ => hg⟩
      rw [inside _ _ (by omega) (show 2*i+1 ≠ 2*k+2 by omega),
          inside _ _ (by omega) (show 2*i+2 ≠ 2*k+2 by omega),
          inside _ _ (by omega) (show 2*i+3 ≠ 2*k+2 by omega)]
      exact ⟨fun _ => hl i (by omega),fun _ => hr i (by omega) hi⟩
  · rintro ⟨u,_,_,hx,_,_,h⟩
    have e (i : ℕ) (hi : i ≤ 2*m) (ne : i ≠ 2*k+1) : g i = u (i+1) := by
      rw [hx i hi,ite_eq_right (show i+1 ≠ 2*k+2 by omega)]
    refine ⟨?_,?_,?_,?_⟩
    · rw [hx _ (by omega),ite_eq_left rfl]
    · rw [e _ (by omega) (by omega),e _ (by omega) (by omega)]
      exact ((h k hk).1 (by omega)).trans ((h k hk).2 le_rfl)
    · intro i hi
      rw [e _ (by omega) (by omega),e _ (by omega) (by omega)]
      exact (h i (by omega)).1 (by omega)
    · intro i h1 h2
      rw [e _ (by omega) (by omega),e _ (by omega) (by omega)]
      exact (h i h2).2 (by omega)

/- A physical pass includes the unsuppressed path and rules out
components invisible on the boundary. -/
variable [DecidableEq V] {a : ℕ → V} {M : ℕ → Wires V} {E : Wires V}
def Physical (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ)
    (E : Wires V) (j : ℕ) (loop : Bool) :=
  ∀ c : Color (Site V m), Respects (wires p a M m E) c →
    ∀ q, Routed m j loop (c (.inl p)) (c ∘ leg m) q →
    Constant c ∧ ∀ i ≤ T m, q i = c (.inl p)

private theorem anchor (hj : j ≤ T m) (ev : j%2 = 0) (b : Bool)
    (h : Routed m j false b g q) (hmono : ∀ i, g i = b) :
    ∀ i ≤ T m, q i = b := by
  obtain ⟨h0,ht,hs,hl⟩ := (route_iff hj _).mp h
  have aux (i : ℕ) (hi : i < T m) (hne : i ≠ j) : q i = b := by
    cases i with
    | zero => exact h0
    | succ i =>
      have he := hs i (by unfold T at hi; omega)
      rwa [hmono,ite_eq_right hne,eq_comm] at he
  intro i hi
  by_cases e : i = T m
  · exact e.symm ▸ ht
  by_cases d : i = j
  · subst i
    by_cases z : j = 0
    · exact z.symm ▸ h0
    have hpre := h.2.2.2 (j-1) (by omega)
    have hprev := aux (j-1) (by omega) (by omega)
    rw [show j-1+1 = j by omega] at hpre
    exact (hpre (by simp [omitEdge,show j-1 < j by omega,show (j-1)%2 = 1 by omega])).symm.trans hprev
  · exact aux i (by omega) d

theorem bad_end (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ) (E : Wires V) :
    ¬ Physical p a M m E (T m) true := by
  intro h
  let q : Color ℕ := fun i => decide (i = 0)
  have hc : Respects (wires p a M m E) (fun _ => false) := fun _ _ => rfl
  have hh : Routed m (T m) true false (fun _ => false) q := by
    refine ⟨by simp,by simp [q,T],?_,?_⟩
    · intro i hi
      simp [q,T,show i ≠ 2*m+1 by omega]
    · intro i hi ho
      cases i with
      | zero => simp [omitEdge,hi] at ho
      | succ i => simp [q]
  have he := (h _ hc q hh).2 0 (by omega)
  simp [q] at he

theorem physical_iff {R : Color V → Color ℕ → Prop}
    (hj : j ≤ T m) (ev : j%2 = 0)
    (hr : ∀ f g, R f g ↔ ∃ q, Routed m j false (f p) g q) :
    Physical p a M m E j false ↔ Pass p a M m E R := by
  constructor
  · intro h c hc hR
    obtain ⟨q,hq⟩ := (hr _ _).mp hR
    exact (h c hc q hq).1
  · intro h c hc q hq
    have ct := h c hc ((hr _ _).mpr ⟨q,hq⟩)
    exact ⟨ct,anchor hj ev _ hq (fun i => ct _ _)⟩

variable (hc : ∀ i < m, Change p (a i) (M i) (M (i+1)))

include hc in
theorem atStart :
    Physical p a M m E 0 false ↔ Joined (M 0 ++ E) :=
  (physical_iff (by omega) rfl lift_zero).trans (atRow hc (Nat.zero_le _))

include hc in
theorem atEnd :
    Physical p a M m E (T m) false ↔ Joined (M m ++ E) :=
  (physical_iff le_rfl (by unfold T; omega) lift_last).trans (atRow hc le_rfl)

variable [Fintype V]

include hc in
theorem atCommand (hp : Perfect (M 0)) (he : Perfect E) (hk : k < m) :
    Physical p a M m E (2*k+2) false ↔
      ¬(Joined (M k ++ E) ↔ Joined (M (k+1) ++ E)) :=
  (physical_iff (by unfold T; omega) (by omega) (lift_middle hk)).trans (exit_iff hc hp he hk)

/-- Include both edge choices at the far end, and the actual degree
equations for every root vertex. This also determines the omitted edges. -/
def Success (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ)
    (E : Wires V) (j : ℕ) (loop : Bool) (s : ℕ → Bool) :=
  FitsPath m j s ∧ (loop = true → j = T m) ∧ Physical p a M m E j loop

include hc in
theorem success_iff (hp : Perfect (M 0)) (he : Perfect E)
    (h0 : ¬Joined (M 0 ++ E)) (hm : ¬Joined (M m ++ E))
    (j : ℕ) (loop : Bool) (s : ℕ → Bool) :
    Success p a M m E j loop s ↔
    loop = false ∧ (∀ i ≤ T m, s i = omitEdge j i) ∧
      ∃ k < m, j = 2*k+2 ∧ ¬(Joined (M k ++ E) ↔ Joined (M (k+1) ++ E)) := by
  unfold Success
  rw [path_iff]
  constructor
  · rintro ⟨⟨hj,hp',hs⟩,hl,h⟩
    cases loop
    · have ne : j ≠ 0 := by
        intro e
        subst j
        exact h0 ((atStart hc).mp h)
      have ne' : j ≠ T m := by
        intro e
        subst j
        exact hm ((atEnd hc).mp h)
      unfold T at ne'
      obtain ⟨k,hk,rfl⟩ : ∃ k < m, j = 2*k+2 := ⟨j/2-1,by omega,by omega⟩
      exact ⟨rfl,hs,k,hk,rfl,(atCommand hc hp he hk).mp h⟩
    · rw [hl rfl] at h
      exact (bad_end p a M m E h).elim
  · rintro ⟨rfl,hs,k,hk,rfl,hh⟩
    exact ⟨⟨by omega,by omega,hs⟩,by simp,(atCommand hc hp he hk).mpr hh⟩

open Pairing
/-- The new root test for actual legal command lists. No final-mate
assumption, lower bound on word length, or fixed pivot partner is used. -/
theorem word_iff {n : ℕ} [NeZero n] {W cmds D : Wiring}
    (hw : Matches n W) (hl : legalWord W cmds = true) (hd : Matches n D)
    (h0 : ¬Passes n W D) (hm : ¬Passes n (cmds.foldl step W) D)
    (j : ℕ) (loop : Bool) (s : ℕ → Bool) :
    Success (pin n 0) (fun i => pin n (target cmds i)) (fun i => pins n (stateAt W cmds i))
      cmds.length (pins n D) j loop s ↔
    loop = false ∧ (∀ i ≤ T cmds.length, s i = omitEdge j i) ∧
      ∃ k < cmds.length, j = 2*k+2 ∧ ¬(Passes n (stateAt W cmds k) D ↔
        Passes n (stateAt W cmds (k+1)) D) := by
  obtain ⟨hs,hc'⟩ := trace_spec hw hl
  have cp := fun i (hi : i < cmds.length) =>
    lift_change (hs i) (target_bound (hs (i+1)) (hc' i hi)) (hc' i hi)
  have eq := fun k => joined_iff_passes (hs k) hd
  have final : ¬Passes n (stateAt W cmds cmds.length) D := by simpa [stateAt] using hm
  rw [success_iff cp (hs 0).perfect hd.perfect (mt (eq 0).mp h0)
       (mt (eq _).mp final)]
  simp only [eq]

end SmithOdd.OddPath

#print axioms SmithOdd.OddPath.word_iff
