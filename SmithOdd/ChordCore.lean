module

public import SmithOdd.Pairing
public import SmithOdd.Connectivity

/-!
The 16-cycle with internal chord 1--7. We characterize *all* omitted
matchings by their degree equations. For each possible active matching
and each exterior a checked, nonconstant cut on the actual 30 vertices
(including the 14 terminals) witnesses disconnection.
-/

@[expose] public section
namespace SmithOdd.ChordCore
open Pairing Network

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- t = 0 denotes a passive row. For t ≠ 0 the holes are positions 0 and t. -/
def hole (t i : ℕ) := t != 0 && (i == 0 || i == t)
def tip (i : ℕ) := i == 1 || i == 7
def positions := List.range 16
def label (i : ℕ) : ℕ :=
  [0,0,2,8,9,6,3,0,5,7,4,1,12,13,10,11][i]?.getD 0

/-- At position i, u and v record the omitted cycle edges just before
and after i. The omitted chord contributes at its two ends. -/
def degree (t : ℕ) (c : Bool) (i : ℕ) (u v : Bool) :=
  u.toNat + v.toNat + (c && tip i).toNat = (if hole t i then 0 else 1)

def prev (i : ℕ) := if i = 0 then 15 else i-1

def Fits (t : ℕ) (c : Bool) (m : ℕ → Bool) : Prop :=
  t < 16 ∧ tip t = false ∧ ∀ i < 16, degree t c i (m (prev i)) (m i)

def next (t : ℕ) (c : Bool) (i : ℕ) (u : Bool) : Bool :=
  !(hole t i || (c && tip i) || u)

theorem forced {t i : ℕ} {c u v : Bool} (h : degree t c i u v) :
    v = next t c i u := by
  unfold degree at h
  unfold next
  generalize hole t i = a at *
  generalize tip i = b at *
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> simp_all

/-- With a prescribed wrap edge, every later decision is forced. -/
def plan (t : ℕ) (c s : Bool) : ℕ → Bool
  | 0 => next t c 0 s
  | i+1 => next t c (i+1) (plan t c s i)

theorem unique {t : ℕ} {c : Bool} {m : ℕ → Bool} (h : Fits t c m) (i : ℕ) (hi : i < 16) :
    m i = plan t c (m 15) i := by
  induction i with
  | zero => exact forced (h.2.2 0 hi)
  | succ i ih =>
    have eq := forced (h.2.2 (i+1) hi)
    rw [show prev (i+1) = i by simp [prev], ih (by omega)] at eq
    exact eq

def check (t : ℕ) (c s : Bool) : Bool :=
  let p := plan t c s
  !(tip t) && (p 15 == s) && positions.all fun i =>
    (p (prev i)).toNat + (p i).toNat + (c && tip i).toNat == (if hole t i then 0 else 1)

def allowed (t : ℕ) (c s : Bool) : Bool :=
  if t == 0 then !c
  else !s && (if c then [2,4,6].contains t else [3,5,9,11,13,15].contains t)

theorem classify : ∀ (t : Fin 16) (c s : Bool),
    check t.val c s = allowed t.val c s := by decide +kernel

theorem fits_iff {t : ℕ} {c : Bool} {m : ℕ → Bool} (ht : t < 16) :
    Fits t c m ↔ allowed t c (m 15) = true ∧ ∀ i < 16, m i = plan t c (m 15) i := by
  rw [← classify ⟨t,ht⟩ c (m 15)]
  change Fits t c m ↔ check t c (m 15) = true ∧ _
  have aux (i : ℕ) (hi : i < 16) : prev i < 16 := by unfold prev; split <;> omega
  simp only [check, positions, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · intro h
    have he := unique h
    refine ⟨⟨⟨h.2.1,(he 15 (by decide)).symm⟩,?_⟩,he⟩
    intro i hi
    rw [← he i hi, ← he (prev i) (aux i hi)]
    exact h.2.2 i hi
  · rintro ⟨⟨⟨h1,_⟩,h2⟩,he⟩
    refine ⟨ht,h1,fun i hi => ?_⟩
    rw [he i hi, he _ (aux i hi)]
    exact h2 i hi

/-- The bound 16 is only for internal cycle positions. Labels 0..13
are kept distinct from the physical cycle vertices 14..29. -/
def physical (t : ℕ) (c : Bool) (m : ℕ → Bool) : Wiring :=
  (positions.flatMap fun i => if m i then [] else [(14+i,14+((i+1)%16))]) ++
  (if c then [] else [(15,21)]) ++
  (positions.flatMap fun i => if tip i || hole t i then [] else [(14+i,label i)]) ++
  (if t == 0 then [] else [(0,label t)])

def exterior (a : Bool) : Wiring :=
  (0,13) :: (if a then [(1,2),(3,5),(4,6)] else [(1,5),(2,6),(3,4)]) ++ signal 7 a

theorem physical_forced {t : ℕ} {c : Bool} {m : ℕ → Bool} (h : Fits t c m) :
    physical t c m = physical t c (plan t c (m 15)) := by
  unfold physical
  congr 3
  apply List.flatMap_congr
  intro i hi
  rw [unique h i (List.mem_range.mp hi)]

/-- The cut masks are certificates only. The decision below checks every
kept physical edge, wire, virtual connection and exterior edge individually.
The cut separates *terminals*, a stronger condition than a nonconstant
coloring of the core alone. -/
def mask (t : ℕ) (a : Bool) : ℕ :=
  match t with
  | 2 => if a then 529282775 else 403449413
  | 3 => if a then 972615161 else 429860829
  | 4 => if a then 1066401751 else 402662913
  | 5 => if a then 427828433 else 429860829
  | 6 => if a then 435692793 else 428222361
  | 9 => if a then 402662529 else 403646405
  | 11 => if a then 955510191 else 416229351
  | 13 => if a then 8193 else 8193
  | 15 => if a then 252656471 else 201340929
  | _ => 0

def paint (t : ℕ) (a : Bool) (v : ℕ) := (mask t a).testBit v

def checkCut (t : ℕ) (c s a : Bool) : Bool :=
  let w := physical t c (plan t c s) ++ exterior a
  let f := paint t a
  w.all (fun e => f e.1 == f e.2) && (List.range 14).any (fun i => f i != f 0)

theorem cuts : ∀ (t : Fin 16) (c s a : Bool),
    t.val ≠ 0 → allowed t.val c s = true → checkCut t.val c s a = true := by
  decide +kernel

theorem active_cut {t : ℕ} {c : Bool} {m : ℕ → Bool} (h : Fits t c m) (ht : t ≠ 0)
    (a : Bool) :
    Respects (physical t c m ++ exterior a) (paint t a) ∧
      ∃ i < 14, paint t a i ≠ paint t a 0 := by
  rw [physical_forced h]
  have hcut := cuts ⟨t,h.1⟩ c (m 15) a ht ((fits_iff h.1).mp h).1
  simpa [checkCut, Respects, List.all_eq_true, List.any_eq_true, or_imp, forall_and] using hcut

/-- A concrete statement of failure of connectedness, with no extra
vertices outside the 30 physical and terminal vertices. -/
def on30 (w : Wiring) : Wires (Fin 30) :=
  w.map (fun e => (Fin.ofNat 30 e.1, Fin.ofNat 30 e.2))

theorem bounds : ∀ (t : Fin 16) (c s a : Bool),
    allowed t.val c s = true →
      (physical t.val c (plan t.val c s) ++ exterior a).all
        (fun e => e.1 < 30 && e.2 < 30) = true := by decide +kernel

theorem active_disconnected {t : ℕ} {c : Bool} {m : ℕ → Bool} (h : Fits t c m)
    (ht : t ≠ 0) (a : Bool) :
    ¬(graph (on30 (physical t c m ++ exterior a))).Preconnected := by
  obtain ⟨hr,i,hi,hn⟩ := active_cut h ht a
  rw [physical_forced h] at hr ⊢
  have hb := bounds ⟨t,h.1⟩ c (m 15) a ((fits_iff h.1).mp h).1
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rw [← joined_iff]
  intro hj
  have hr' : Respects (on30 (physical t c (plan t c (m 15)) ++ exterior a))
      (fun v => paint t a v.val) := by
    intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have h1 := hb u hu
    change paint t a (u.1 % 30) = paint t a (u.2 % 30)
    rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2]
    exact hr u hu
  exact hn (hj _ hr' ⟨i,by omega⟩ 0)

/-- The passive support, adjustment words and phase-dependent target. -/
def core (y : Bool) : Wiring :=
  if y then [(0,3),(1,4),(2,8),(5,7),(6,9),(10,11),(12,13)]
  else [(0,11),(1,12),(2,5),(3,6),(4,7),(8,9),(10,13)]

def word (y : Bool) : Wiring :=
  if y then [(8,2),(6,9),(5,7),(1,4)] else [(12,1),(10,13),(1,11)]

def target (y : Bool) : Wiring :=
  [(0,1),(8,9),(10,11),(12,13)] ++ signal 2 (!y)

theorem adjustments (y a : Bool) :
    isMatching 14 (exterior a) = true ∧ legalWord (core y) (word y) = true ∧
    same 14 ((word y).foldl step (core y)) (target y) = true ∧
    (history (core y) (word y)).all
      (fun w => isMatching 14 w && oneCircuit 14 w (exterior a)) = true := by
  cases y <;> cases a <;> decide +kernel

theorem exact_passives {c : Bool} {m : ℕ → Bool} :
    Fits 0 c m ↔ c = false ∧ ∃ s, ∀ i < 16, m i = plan 0 false s i := by
  rw [fits_iff (by decide)]
  constructor
  · rintro ⟨h,he⟩
    have : c = false := by simpa [allowed] using h
    subst c
    exact ⟨rfl,_,he⟩
  · rintro ⟨rfl,s,he⟩
    have h : m 15 = s := by rw [he 15 (by decide)]; cases s <;> decide +kernel
    rw [h]
    exact ⟨rfl,he⟩

def project (s : Bool) (k : ℕ) : ℕ :=
  if tip k then (if s then 0 else 2) else label k

theorem terminals_bound : ∀ (s : Bool) (k : Fin 16), project s k.val < 14 := by
  decide +kernel

private theorem passive0 :
    physical 0 false (plan 0 false false) =
      [(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,14),(15,21),(14,0),(16,2),(17,8),(18,9),(19,6),(20,3),(22,5),(23,7),(24,4),(25,1),(26,12),(27,13),(28,10),(29,11)] := by
  decide +kernel

private theorem passive1 :
    physical 0 false (plan 0 false true) =
      [(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(15,21),(14,0),(16,2),(17,8),(18,9),(19,6),(20,3),(22,5),(23,7),(24,4),(25,1),(26,12),(27,13),(28,10),(29,11)] := by
  decide +kernel

private theorem empty (f : Color ℕ) : Respects [] f := by simp [Respects]

/-- Suppression is exact. The second conjunct anchors every internal vertex
to an actual external terminal, ruling out a hidden disconnected circuit. -/
theorem passive_iff (s : Bool) (f : Color ℕ) :
    Respects (physical 0 false (plan 0 false s)) f ↔
    Respects (core s) f ∧ ∀ i < 16, f (14+i) = f (project s i) := by
  have enum (p : ℕ → Prop) : (∀ i < 16, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15 := by
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      true_and, and_assoc]
  rw [enum]
  cases s
  · rw [passive0]
    simp only [core, Bool.false_eq_true, ↓reduceIte, respects_cons, empty, and_true]
    change _ ↔ _ ∧ f 14 = f 0 ∧ f 15 = f 2 ∧ f 16 = f 2 ∧ f 17 = f 8 ∧ f 18 = f 9 ∧ f 19 = f 6 ∧ f 20 = f 3 ∧ f 21 = f 2 ∧ f 22 = f 5 ∧ f 23 = f 7 ∧ f 24 = f 4 ∧ f 25 = f 1 ∧ f 26 = f 12 ∧ f 27 = f 13 ∧ f 28 = f 10 ∧ f 29 = f 11
    grind
  · rw [passive1]
    simp only [core, ↓reduceIte, respects_cons, empty, and_true]
    change _ ↔ _ ∧ f 14 = f 0 ∧ f 15 = f 0 ∧ f 16 = f 2 ∧ f 17 = f 8 ∧ f 18 = f 9 ∧ f 19 = f 6 ∧ f 20 = f 3 ∧ f 21 = f 0 ∧ f 22 = f 5 ∧ f 23 = f 7 ∧ f 24 = f 4 ∧ f 25 = f 1 ∧ f 26 = f 12 ∧ f 27 = f 13 ∧ f 28 = f 10 ∧ f 29 = f 11
    grind


/-- A verified traversal in the existing Pairing API implies connectivity
in the Network API. This implication does not require any matching assumption. -/
theorem partner_eq {f : Color ℕ} {w : Wiring} (h : Respects w f) (i : ℕ) :
    f (partner i w) = f i := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨a,b⟩
    rw [respects_cons] at h
    simp only [partner, beq_iff_eq]
    split_ifs with h1 h2
    · subst i; exact h.1.symm
    · subst i; exact h.1
    · exact ih h.2

theorem follow_eq {f : Color ℕ} {w u : Wiring} (hw : Respects w f) (hu : Respects u f)
    {i v n : ℕ} (h : i ∈ follow w u v n) : f i = f v := by
  induction n generalizing w u v with
  | zero => simpa [follow] using congrArg f (show i = v by simpa [follow] using h)
  | succ n ih =>
    rw [follow, List.mem_cons] at h
    rcases h with rfl|h
    · rfl
    · exact (ih hu hw h).trans (partner_eq hw _)

theorem visited_eq {f : Color ℕ} {w u : Wiring} {n : ℕ} (h : oneCircuit n w u = true)
    (hr : Respects (w ++ u) f) (i : ℕ) (hi : i < n) : f i = f 0 := by
  simp only [oneCircuit, Bool.and_eq_true] at h
  have hs := h.2
  have ht := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  simp at ht
  obtain ⟨hw,hu⟩ := respects_append.mp hr
  exact follow_eq hw hu (List.mem_of_mem_take ht)

theorem phase_connected (y a : Bool) :
    (graph (on30 (physical 0 false (plan 0 false y) ++ exterior a))).Preconnected := by
  rw [← joined_iff]
  intro f hf
  let g : ℕ → Bool := fun i => f (Fin.ofNat 30 i)
  have hr : Respects (physical 0 false (plan 0 false y) ++ exterior a) g :=
    fun _ he => hf _ (List.mem_map.mpr ⟨_,he,rfl⟩)
  rw [respects_append,passive_iff] at hr
  have hc : oneCircuit 14 (core y) (exterior a) = true := by
    cases y <;> cases a <;> decide +kernel
  have hb := visited_eq hc (respects_append.mpr ⟨hr.1.1,hr.2⟩)
  have all (i : Fin 30) : f i = g 0 := by
    have he : f i = g i.val := by
      simp [g, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    rw [he]
    by_cases hi : i.val < 14
    · exact hb _ hi
    · have hl : i.val - 14 < 16 := by omega
      have ht := hr.1.2 (i.val - 14) hl
      rw [show 14 + (i.val - 14) = i.val by omega] at ht
      exact ht.trans (hb _ (terminals_bound y ⟨_,hl⟩))
  exact fun i j => (all i).trans (all j).symm

/-- The physical core is connected in either exterior exactly on the
passive matchings, quantified over all solutions of the degree equations. -/
theorem connected_iff_passive {t : ℕ} {c : Bool} {m : ℕ → Bool} (h : Fits t c m)
    (a : Bool) :
    (graph (on30 (physical t c m ++ exterior a))).Preconnected ↔ t = 0 := by
  constructor
  · intro hc
    by_contra ht
    exact active_disconnected h ht a hc
  · rintro rfl
    obtain ⟨rfl,_⟩ := exact_passives.mp h
    rw [physical_forced h]
    exact phase_connected _ _

end SmithOdd.ChordCore
