module
public import SmithOdd.ChordCore
public import SmithOdd.ChordParity

/-!
A direct physical check of the finished 58-vertex child with no additional
ordinary reads. The wiring below can be used as a fixed gadget in its own
right. We use arbitrary omission bits, not a fixed list of expected rows.
-/
@[expose] public section
namespace SmithOdd.ChordChild
open Network Pairing ChordCore

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

/-- The terminals are 0..13, and cycle position i is vertex 14+i.
Positions 19 and 25 have the chord. Position 0 is the child entry. -/
def wires : Wiring :=
  [(35,49),(37,55),(38,51),(40,61),(43,19),(44,31),(46,25),(47,29),(27,32),(30,23),(21,26),(24,17),(15,20),(18,67),(53,48),(50,57),(59,54),(56,63),(65,60),(62,69),(71,66),(2,34),(8,58),(9,36),(6,64),(3,52),(5,70),(7,41),(4,42),(1,68),(12,22),(13,45),(10,16),(11,28)]

theorem exact_wiring :
    isMatching 72 ((0,14)::(33,39)::wires) = true := by decide +kernel

theorem layout : ChordParity.Layout 58 19 25 :=
  ChordParity.expanded 3 4

def redirect (j i : ℕ) := if i == 14 + j then 0 else i

def physical (j : ℕ) (c : Bool) (m : ℕ → Bool) : Wiring :=
  ((List.range 58).flatMap fun i => if m i then [] else [(14+i,14+((i+1)%58))]) ++
    (if c then [] else [(33,39)]) ++
    (if j == 0 then (0,14)::wires else
      wires.map fun e => (redirect j e.1,redirect j e.2))

theorem congr_bits {j : ℕ} {c : Bool} {m m' : ℕ → Bool}
    (h : ∀ i < 58, m i = m' i) : physical j c m = physical j c m' := by
  unfold physical
  congr 2
  apply List.flatMap_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

def mask (j : ℕ) (a : Bool) : ℕ :=
  match j with
  | 1 => if a then 434166465516026625 else 131948348979201
  | 3 => if a then 2474054698411371330305 else 2473620663894204282881
  | 5 => if a then 434166465514453761 else 131948347406337
  | 7 => if a then 105553216937985 else 105553216937985
  | 9 => if a then 2473620637499050221569 else 2473620637499050221569
  | 11 => if a then 105553116274689 else 105553116274689
  | 13 => if a then 2248311916406162531583 else 2248745950923329579007
  | 15 => if a then 4721932448350586529023 else 4722366482867753576447
  | 17 => if a then 2248311916399720080639 else 2248745950916887128063
  | 20 => if a then 470500199018559125207 else 27778308260946454085
  | 21 => if a then 4279644598588843224569 else 28219104997962622941
  | 22 => if a then 2944554765442300772311 else 105553166804481
  | 23 => if a then 27778314651857790161 else 28219104997962622941
  | 24 => if a then 1805590032216641185017 else 440902066844673945
  | 27 => if a then 105553166804097 else 28212342726573893573
  | 29 => if a then 4694588249372306173359 else 2248739163897896839143
  | 31 => if a then 8193 else 8193
  | 33 => if a then 470934160917173910359 else 52780597262337
  | 35 => if a then 470500126502280770135 else 27778466646199582277
  | 37 => if a then 2944121081496688456279 else 2501399421640607268421
  | 39 => if a then 470500970927210902103 else 27779311071129714245
  | 41 => if a then 52985950384641 else 264093038755329
  | 43 => if a then 2473650562852912689665 else 2473650773960001060353
  | 45 => if a then 54096181478830593 else 54307288567201281
  | 47 => if a then 919001715557220225 else 919001715557220225
  | 49 => if a then 2476461023426015133569 else 2476461023426015133569
  | 51 => if a then 4377766229377761153 else 4377766229377761153
  | 53 => if a then 59718011644646735825 else 59732366919998586845
  | 55 => if a then 2656316791338823581649 else 2656331146614175432669
  | 57 => if a then 281078940529161355217 else 281093295804513206237
  | _ => 0

def paint (j : ℕ) (a : Bool) (i : ℕ) := (mask j a).testBit i

def omitted (j : ℕ) (c : Bool) :=
  if c then ChordParity.fourForced 19 25 j else Ring.forced j

def checkCut (j : ℕ) (c a : Bool) : Bool :=
  let W := physical j c (omitted j c) ++ exterior a
  let f := paint j a
  W.all (fun e => f e.1 == f e.2) && (List.range 14).any (fun i => f i != f 0)

def allowed (j : ℕ) (c : Bool) :=
  if c then decide (19 < j ∧ j < 25 ∧ j%2 = 0)
  else decide (0 < j ∧ j < 58 ∧ j ≠ 19 ∧ j ≠ 25 ∧ j%2 = 1)

theorem thirty_exits : (((List.range 58).filter fun j =>
    allowed j false || allowed j true).length = 30) := by decide +kernel

theorem cuts : ∀ (j : Fin 58) (c a : Bool), allowed j.val c = true →
    checkCut j.val c a = true := by decide +kernel

theorem active_cut {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 58 19 25 j c m) (a : Bool) :
    Respects (physical j c m ++ exterior a) (paint j a) ∧
      ∃ i < 14, paint j a i ≠ paint j a 0 := by
  have hj := h.2.1
  rw [ChordParity.active_iff layout] at h
  have aux : allowed j c = true ∧ ∀ i < 58, m i = omitted j c i := by
    cases c <;> simp [allowed,omitted] at * <;> tauto
  rw [congr_bits aux.2]
  have hc := cuts ⟨j,hj⟩ c a aux.1
  simpa [checkCut, Respects, List.all_eq_true, List.any_eq_true, or_imp, forall_and] using hc


/-- Path labels for each cycle vertex, attached to an external terminal.
Including these equalities rules out an invisible cycle. -/
def project (y : Bool) (i : ℕ) :=
  (if y then [0,0,10,10,4,4,0,0,12,12,10,10,0,0,10,10,12,12,0,0,2,2,8,8,0,0,6,6,4,4,12,12,10,10,2,2,0,0,2,2,8,8,0,0,8,8,6,6,0,0,6,6,4,4,0,0,4,4] else [0,10,10,0,0,10,10,12,12,0,0,12,12,10,10,0,0,10,10,2,2,8,8,3,3,2,2,4,4,10,10,12,12,0,0,8,8,3,3,0,0,3,3,8,8,0,0,2,2,3,3,0,0,0,0,2,2,0])[i]?.getD 0

theorem project_bound : ∀ (y : Bool) (i : Fin 58), project y i.val < 14 := by
  decide +kernel

private theorem empty (f : Color ℕ) : Respects [] f := by simp [Respects]
private theorem passive0 :
    physical 0 false (Ring.alt true) =
      [(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,64),(65,66),(67,68),(69,70),(71,14),(33,39),(0,14),(35,49),(37,55),(38,51),(40,61),(43,19),(44,31),(46,25),(47,29),(27,32),(30,23),(21,26),(24,17),(15,20),(18,67),(53,48),(50,57),(59,54),(56,63),(65,60),(62,69),(71,66),(2,34),(8,58),(9,36),(6,64),(3,52),(5,70),(7,41),(4,42),(1,68),(12,22),(13,45),(10,16),(11,28)] := by
  decide +kernel

private theorem passive1 :
    physical 0 false (Ring.alt false) =
      [(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(33,39),(0,14),(35,49),(37,55),(38,51),(40,61),(43,19),(44,31),(46,25),(47,29),(27,32),(30,23),(21,26),(24,17),(15,20),(18,67),(53,48),(50,57),(59,54),(56,63),(65,60),(62,69),(71,66),(2,34),(8,58),(9,36),(6,64),(3,52),(5,70),(7,41),(4,42),(1,68),(12,22),(13,45),(10,16),(11,28)] := by
  decide +kernel

theorem passive_iff (y : Bool) (f : Color ℕ) :
    Respects (physical 0 false (Ring.alt (!y))) f ↔
    Respects (target y) f ∧ ∀ i < 58, f (14+i) = f (project y i) := by
  have enum (p : ℕ → Prop) : (∀ i < 58, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15 ∧ p 16 ∧ p 17 ∧ p 18 ∧ p 19 ∧ p 20 ∧ p 21 ∧ p 22 ∧ p 23 ∧ p 24 ∧ p 25 ∧ p 26 ∧ p 27 ∧ p 28 ∧ p 29 ∧ p 30 ∧ p 31 ∧ p 32 ∧ p 33 ∧ p 34 ∧ p 35 ∧ p 36 ∧ p 37 ∧ p 38 ∧ p 39 ∧ p 40 ∧ p 41 ∧ p 42 ∧ p 43 ∧ p 44 ∧ p 45 ∧ p 46 ∧ p 47 ∧ p 48 ∧ p 49 ∧ p 50 ∧ p 51 ∧ p 52 ∧ p 53 ∧ p 54 ∧ p 55 ∧ p 56 ∧ p 57 := by
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      true_and, and_assoc]
  rw [enum]
  cases y
  · simp only [Bool.not_false, passive0, target, signal, ↓reduceIte, List.cons_append,
      List.nil_append, respects_cons, empty, and_true]
    change _ ↔ _ ∧ f 14 = f 0 ∧ f 15 = f 10 ∧ f 16 = f 10 ∧ f 17 = f 0 ∧ f 18 = f 0 ∧ f 19 = f 10 ∧ f 20 = f 10 ∧ f 21 = f 12 ∧ f 22 = f 12 ∧ f 23 = f 0 ∧ f 24 = f 0 ∧ f 25 = f 12 ∧ f 26 = f 12 ∧ f 27 = f 10 ∧ f 28 = f 10 ∧ f 29 = f 0 ∧ f 30 = f 0 ∧ f 31 = f 10 ∧ f 32 = f 10 ∧ f 33 = f 2 ∧ f 34 = f 2 ∧ f 35 = f 8 ∧ f 36 = f 8 ∧ f 37 = f 3 ∧ f 38 = f 3 ∧ f 39 = f 2 ∧ f 40 = f 2 ∧ f 41 = f 4 ∧ f 42 = f 4 ∧ f 43 = f 10 ∧ f 44 = f 10 ∧ f 45 = f 12 ∧ f 46 = f 12 ∧ f 47 = f 0 ∧ f 48 = f 0 ∧ f 49 = f 8 ∧ f 50 = f 8 ∧ f 51 = f 3 ∧ f 52 = f 3 ∧ f 53 = f 0 ∧ f 54 = f 0 ∧ f 55 = f 3 ∧ f 56 = f 3 ∧ f 57 = f 8 ∧ f 58 = f 8 ∧ f 59 = f 0 ∧ f 60 = f 0 ∧ f 61 = f 2 ∧ f 62 = f 2 ∧ f 63 = f 3 ∧ f 64 = f 3 ∧ f 65 = f 0 ∧ f 66 = f 0 ∧ f 67 = f 0 ∧ f 68 = f 0 ∧ f 69 = f 2 ∧ f 70 = f 2 ∧ f 71 = f 0
    grind
  · simp only [Bool.not_true,passive1,target,signal,Bool.false_eq_true,↓reduceIte,
      List.cons_append, List.nil_append, respects_cons, empty, and_true]
    change _ ↔ _ ∧ f 14 = f 0 ∧ f 15 = f 0 ∧ f 16 = f 10 ∧ f 17 = f 10 ∧ f 18 = f 4 ∧ f 19 = f 4 ∧ f 20 = f 0 ∧ f 21 = f 0 ∧ f 22 = f 12 ∧ f 23 = f 12 ∧ f 24 = f 10 ∧ f 25 = f 10 ∧ f 26 = f 0 ∧ f 27 = f 0 ∧ f 28 = f 10 ∧ f 29 = f 10 ∧ f 30 = f 12 ∧ f 31 = f 12 ∧ f 32 = f 0 ∧ f 33 = f 0 ∧ f 34 = f 2 ∧ f 35 = f 2 ∧ f 36 = f 8 ∧ f 37 = f 8 ∧ f 38 = f 0 ∧ f 39 = f 0 ∧ f 40 = f 6 ∧ f 41 = f 6 ∧ f 42 = f 4 ∧ f 43 = f 4 ∧ f 44 = f 12 ∧ f 45 = f 12 ∧ f 46 = f 10 ∧ f 47 = f 10 ∧ f 48 = f 2 ∧ f 49 = f 2 ∧ f 50 = f 0 ∧ f 51 = f 0 ∧ f 52 = f 2 ∧ f 53 = f 2 ∧ f 54 = f 8 ∧ f 55 = f 8 ∧ f 56 = f 0 ∧ f 57 = f 0 ∧ f 58 = f 8 ∧ f 59 = f 8 ∧ f 60 = f 6 ∧ f 61 = f 6 ∧ f 62 = f 0 ∧ f 63 = f 0 ∧ f 64 = f 6 ∧ f 65 = f 6 ∧ f 66 = f 4 ∧ f 67 = f 4 ∧ f 68 = f 0 ∧ f 69 = f 0 ∧ f 70 = f 4 ∧ f 71 = f 4
    grind

theorem phase_connected {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Passive 58 19 25 c m) (a : Bool) {f : Color ℕ}
    (hf : Respects (physical 0 c m ++ exterior a) f) (i : ℕ) (hi : i < 72) : f i = f 0 := by
  obtain ⟨rfl,hm⟩ := (ChordParity.passive_iff layout c).mp h
  rw [congr_bits hm, respects_append] at hf
  have hh := hf.1
  rw [show Ring.alt (m 0) = Ring.alt (!(!m 0)) by simp,passive_iff] at hh
  have hc : oneCircuit 14 (target (!m 0)) (exterior a) = true := by
    cases m 0 <;> cases a <;> decide +kernel
  have hb := visited_eq hc (respects_append.mpr ⟨hh.1,hf.2⟩)
  by_cases ht : i < 14
  · exact hb _ ht
  · have hl : i - 14 < 58 := by omega
    have he := hh.2 (i-14) hl
    rw [show 14+(i-14) = i by omega] at he
    exact he.trans (hb _ (project_bound _ ⟨_,hl⟩))

end SmithOdd.ChordChild
