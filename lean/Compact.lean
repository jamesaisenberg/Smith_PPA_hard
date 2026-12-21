import Outside

/-! A shorter storage ring. The pair 12--13 denotes the return continuation.
Numbering it here keeps the original selector exterior and read induction.
Based on SmithOdd.ChordChild and SmithOdd.SelectorJoint. -/
namespace SmithOdd.Hub.Compact
open Network Pairing ChordCore

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def wires : Pairing.Wiring := [(15,24),(17,29),(19,34),(20,45),(21,26),(23,27),(30,43),(32,39),(37,41),(38,47),(1,42),(2,40),(3,36),(4,44),(5,22),(6,35),(7,18),(8,16),(9,28),(10,46),(11,33),(12,13)]

def base : ChordRing where
  r := 14
  many := by decide
  n := 34
  l := 11
  parity := ⟨by decide,by decide,by decide,by decide,by decide⟩
  body := wires
  cover := by decide +kernel

theorem layout : ChordParity.Layout 34 11 17 := base.parity

abbrev physical := base.physical

theorem congr_bits {j : ℕ} {c : Bool} {m m' : ℕ → Bool}
    (h : ∀ i < 34, m i = m' i) : physical j c m = physical j c m' := by
  unfold physical ChordRing.physical ChordRing.cycle
  congr 2
  apply List.flatMap_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

def mask (j : ℕ) (a : Bool) : ℕ :=
  match j with
  | 1 => if a then 427831809 else 105579315478017
  | 3 => if a then 175896088605311 else 281474976251519
  | 5 => if a then 175921858607999 else 25769818113
  | 7 => if a then 149403113419271 else 28174550251997
  | 9 => if a then 402665985 else 133728072318941
  | 12 => if a then 105579695521665 else 105579695521665
  | 13 => if a then 132072341454841 else 175921387534847
  | 14 => if a then 12801 else 253326834794403
  | 15 => if a then 132072341454841 else 25770801537
  | 16 => if a then 26491773530745 else 28174449588701
  | 19 => if a then 805518081 else 14337
  | 21 => if a then 175801383517015 else 1662152357957
  | 23 => if a then 8260027628295 else 113864901345255
  | 25 => if a then 13690419969 else 12884916225
  | 27 => if a then 273778395316217 else 168172716095513
  | 29 => if a then 141579084102401 else 141578278598657
  | 31 => if a then 158278134004527 else 154772635187235
  | 33 => if a then 838324140801 else 837518637057
  | _ => 0

def paint (j : ℕ) (a : Bool) (i : ℕ) := (mask j a).testBit i

def omitted (j : ℕ) (c : Bool) :=
  if c then ChordParity.fourForced 11 17 j else Ring.forced j

def checkCut (j : ℕ) (c a : Bool) : Bool :=
  let W := physical j c (omitted j c) ++ exterior a
  let f := paint j a
  W.all (fun e => f e.1 == f e.2) && (List.range 14).any (fun i => f i != f 0)

def allowed (j : ℕ) (c : Bool) :=
  if c then decide (11 < j ∧ j < 17 ∧ j%2 = 0)
  else decide (0 < j ∧ j < 34 ∧ j ≠ 11 ∧ j ≠ 17 ∧ j%2 = 1)

theorem exit_count : (((List.range 34).filter fun j =>
    allowed j false || allowed j true).length = 18) := by decide +kernel

theorem cuts : ∀ (j : Fin 34) (c a : Bool), allowed j.val c = true →
    checkCut j.val c a = true := by decide +kernel

theorem active_cut {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 34 11 17 j c m) (a : Bool) :
    Respects (physical j c m ++ exterior a) (paint j a) ∧
      ∃ i < 14, paint j a i ≠ paint j a 0 := by
  have hj := h.2.1
  rw [ChordParity.active_iff layout] at h
  have aux : allowed j c = true ∧ ∀ i < 34, m i = omitted j c i := by
    cases c <;> simp [allowed,omitted] at * <;> tauto
  rw [congr_bits aux.2]
  have hc := cuts ⟨j,hj⟩ c a aux.1
  simpa [checkCut, Respects, List.all_eq_true, List.any_eq_true, or_imp, forall_and] using hc


/-- Path labels for each cycle vertex, attached to an external terminal.
Including these equalities rules out an invisible cycle. -/
def project (y : Bool) (i : ℕ) :=
  (if y then [0,0,8,8,6,6,4,4,4,4,0,0,4,4,8,8,0,0,10,10,6,6,2,2,10,10,2,2,0,0,4,4,10,10] else [0,8,8,4,4,10,10,2,2,8,8,2,2,8,8,4,4,2,2,10,10,3,3,0,0,2,2,0,0,4,4,10,10,0])[i]?.getD 0

theorem project_bound : ∀ (y : Bool) (i : Fin 34), project y i.val < 14 := by
  decide +kernel

private theorem empty (f : Color ℕ) : Respects [] f := by simp [Respects]
private theorem passive0 :
    physical 0 false (Ring.alt true) =
      [(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,14),(25,31),(0,14),(15,24),(17,29),(19,34),(20,45),(21,26),(23,27),(30,43),(32,39),(37,41),(38,47),(1,42),(2,40),(3,36),(4,44),(5,22),(6,35),(7,18),(8,16),(9,28),(10,46),(11,33),(12,13)] := by decide +kernel

private theorem passive1 :
    physical 0 false (Ring.alt false) =
      [(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(25,31),(0,14),(15,24),(17,29),(19,34),(20,45),(21,26),(23,27),(30,43),(32,39),(37,41),(38,47),(1,42),(2,40),(3,36),(4,44),(5,22),(6,35),(7,18),(8,16),(9,28),(10,46),(11,33),(12,13)] := by decide +kernel

theorem passive_iff (y : Bool) (f : Color ℕ) :
    Respects (physical 0 false (Ring.alt (!y))) f ↔
    Respects (ChordCore.target y) f ∧ ∀ i < 34, f (14+i) = f (project y i) := by
  have enum (p : ℕ → Prop) : (∀ i < 34, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15 ∧ p 16 ∧ p 17 ∧ p 18 ∧ p 19 ∧ p 20 ∧ p 21 ∧ p 22 ∧ p 23 ∧ p 24 ∧ p 25 ∧ p 26 ∧ p 27 ∧ p 28 ∧ p 29 ∧ p 30 ∧ p 31 ∧ p 32 ∧ p 33 := by
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      true_and, and_assoc]
  rw [enum]
  cases y
  · simp only [Bool.not_false, passive0, ChordCore.target, signal, ↓reduceIte, List.cons_append,
      List.nil_append, respects_cons, empty, and_true]
    change _ ↔ _ ∧ f 14 = f 0 ∧ f 15 = f 8 ∧ f 16 = f 8 ∧ f 17 = f 4 ∧ f 18 = f 4 ∧ f 19 = f 10 ∧ f 20 = f 10 ∧ f 21 = f 2 ∧ f 22 = f 2 ∧ f 23 = f 8 ∧ f 24 = f 8 ∧ f 25 = f 2 ∧ f 26 = f 2 ∧ f 27 = f 8 ∧ f 28 = f 8 ∧ f 29 = f 4 ∧ f 30 = f 4 ∧ f 31 = f 2 ∧ f 32 = f 2 ∧ f 33 = f 10 ∧ f 34 = f 10 ∧ f 35 = f 3 ∧ f 36 = f 3 ∧ f 37 = f 0 ∧ f 38 = f 0 ∧ f 39 = f 2 ∧ f 40 = f 2 ∧ f 41 = f 0 ∧ f 42 = f 0 ∧ f 43 = f 4 ∧ f 44 = f 4 ∧ f 45 = f 10 ∧ f 46 = f 10 ∧ f 47 = f 0
    grind
  · simp only [Bool.not_true,passive1,ChordCore.target,signal,Bool.false_eq_true,↓reduceIte,
      List.cons_append, List.nil_append, respects_cons, empty, and_true]
    change _ ↔ _ ∧ f 14 = f 0 ∧ f 15 = f 0 ∧ f 16 = f 8 ∧ f 17 = f 8 ∧ f 18 = f 6 ∧ f 19 = f 6 ∧ f 20 = f 4 ∧ f 21 = f 4 ∧ f 22 = f 4 ∧ f 23 = f 4 ∧ f 24 = f 0 ∧ f 25 = f 0 ∧ f 26 = f 4 ∧ f 27 = f 4 ∧ f 28 = f 8 ∧ f 29 = f 8 ∧ f 30 = f 0 ∧ f 31 = f 0 ∧ f 32 = f 10 ∧ f 33 = f 10 ∧ f 34 = f 6 ∧ f 35 = f 6 ∧ f 36 = f 2 ∧ f 37 = f 2 ∧ f 38 = f 10 ∧ f 39 = f 10 ∧ f 40 = f 2 ∧ f 41 = f 2 ∧ f 42 = f 0 ∧ f 43 = f 0 ∧ f 44 = f 4 ∧ f 45 = f 4 ∧ f 46 = f 10 ∧ f 47 = f 10
    grind

theorem phase_connected {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Passive 34 11 17 c m) (a : Bool) {f : Color ℕ}
    (hf : Respects (physical 0 c m ++ exterior a) f) (i : ℕ) (hi : i < 48) : f i = f 0 := by
  obtain ⟨rfl,hm⟩ := (ChordParity.passive_iff layout c).mp h
  rw [congr_bits hm, respects_append] at hf
  have hh := hf.1
  rw [show Ring.alt (m 0) = Ring.alt (!(!m 0)) by simp,passive_iff] at hh
  have hc : oneCircuit 14 (ChordCore.target (!m 0)) (exterior a) = true := by
    cases m 0 <;> cases a <;> decide +kernel
  have hb := visited_eq hc (respects_append.mpr ⟨hh.1,hf.2⟩)
  by_cases ht : i < 14
  · exact hb _ ht
  · have hl : i - 14 < 34 := by omega
    have he := hh.2 (i-14) hl
    rw [show 14+(i-14) = i by omega] at he
    exact he.trans (hb _ (project_bound _ ⟨_,hl⟩))

def response : ResponseSpec base where
  target b := ChordCore.target (!b)
  project b := project (!b)
  bound b i hi := project_bound _ ⟨i,hi⟩
  terminal := by
    intro b i hi
    change i < 14
    cases b <;> simp [ChordCore.target,signal,ends] at hi <;> omega
  realizes b f := by
    have h := passive_iff (!b) f
    rw [Bool.not_not] at h
    exact h

open Fast

def Joint (a t x : Bool) (w : Pairing.Wiring) :=
  ∀ g h : Color ℕ, (∀ i < 14, g (port i) = h i) → Respects (outside a t x) g →
    Respects w h → (∀ i < 32, g i = h 0) ∧ (∀ i < 48, h i = h 0)

theorem failure_joint (a t x : Bool) (w : Pairing.Wiring) (h : (t && !x) = false) :
    ¬Joint a t x w := by
  obtain ⟨hc,ha⟩ := failure a t x h
  intro hj
  have hh := (hj _ (fun _ => false) ha hc (fun _ _ => rfl)).1 3 (by decide)
  cases t <;> contradiction

theorem joint_active (a t x : Bool) {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 34 11 17 j c m) :
    ¬Joint a t x (physical j c m) := by
  by_cases htx : (t && !x) = false
  · exact failure_joint _ _ _ _ htx
  obtain ⟨rfl,rfl⟩ : t = true ∧ x = false := by cases t <;> cases x <;> simp_all
  obtain ⟨hr,i,hi,hne⟩ := active_cut h a
  obtain ⟨hc,he⟩ := respects_append.mp hr
  obtain ⟨hw,ha⟩ := Fast.extend_color a _ he
  exact fun hj => hne ((hj _ _ ha hw hc).2 i (by omega))

theorem cuts_writer (a t x : Bool) : (Fast.writer a t x).Cuts base :=
  fun _ _ _ he => joint_active a t x he

end SmithOdd.Hub.Compact

#print axioms SmithOdd.Hub.Compact.active_cut
#print axioms SmithOdd.Hub.Compact.passive_iff
#print axioms SmithOdd.Hub.Compact.cuts_writer
