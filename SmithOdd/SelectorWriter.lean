module
public import SmithOdd.ChordChild
public import SmithOdd.LeafSelection

/-!
Connecting D4's actual writer and the extra A read to the physical
58-vertex storage child. Both networks share terminals 0..13 only.
-/
@[expose] public section
namespace SmithOdd.SelectorWriter
open Network Pairing ChordCore

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def V (a y : Bool) := !(a && !y)

theorem conditions (a f y : Bool) :
    let d := a && !y
    oneCircuit 14 pre (inputs f (V a y)) = d ∧
    oneCircuit 14 post (inputs f (V a y)) = (d ^^ f) ∧
    oneCircuit 14 third (inputs f (V a y)) = f := by
  cases a <;> cases f <;> cases y <;> decide +kernel

theorem prefixes (a f y : Bool) :
    ((a && !y) = true → (history initial14 routeB).all
      (fun w => oneCircuit 14 w (inputs f (V a y))) = true) ∧
    (((a && !y) ^^ f) = true → (history initial14 routeA).all
      (fun w => oneCircuit 14 w (inputs f (V a y))) = true) := by
  cases a <;> cases f <;> cases y <;> decide +kernel

/-- F occupies 14..19. The first A occupies 20..25. The AND output is
(22,23,24,5,6,7), negated below. Contact 1 faces the writer pivot and
26 is the input of the extra read, with its output at contact 12. -/
def index (i : ℕ) := [1,14,15,16,17,18,19,22,5,6,23,24,7,26][i]?.getD 0
def replaceFirst (i : ℕ) := if i = 7 then 26 else i

def writer (a f : Bool) : Wiring :=
  (third.map fun e => (index e.1,index e.2)) ++
  [(20,3),(21,4),(25,2),(0,13)] ++ signal 14 f ++ signal 20 a ++
  ((signal 7 a).map fun e => (replaceFirst e.1,replaceFirst e.2))

/-- All terminals have color false. The two detached endpoints are true. -/
def failed (i : ℕ) := i == 14 || i == 15

theorem false_cut (a : Bool) : Respects (writer a false) failed := by
  have h : (writer a false).all (fun e => failed e.1 == failed e.2) = true := by
    cases a <;> decide +kernel
  exact fun e he => beq_iff_eq.mp (List.all_eq_true.mp h e he)

def project (a : Bool) (i : ℕ) :=
  (if a then [4,4,1,4,4,1,3,4,1,3,4,1,7] else [2,2,1,2,2,1,3,3,1,1,2,2,7])[i]?.getD 0

theorem project_bound : ∀ (a : Bool) (i : Fin 13), project a i.val < 14 := by
  decide +kernel

private theorem empty (g : Color ℕ) : Respects [] g := by simp [Respects]

theorem suppressed (a : Bool) (g : Color ℕ) :
    Respects (writer a true) g ↔ Respects (exterior a) g ∧
      ∀ i < 13, g (14+i) = g (project a i) := by
  have enum (p : ℕ → Prop) : (∀ i < 13, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 := by
    simp only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,
      true_and,and_assoc]
  rw [enum]
  cases a
  · have he : writer false true = [(1,16),(14,15),(18,24),(6,17),(23,5),(19,22),(7,26),(20,3),(21,4),(25,2),(0,13),(14,17),(16,19),(18,15),(20,21),(22,23),(24,25),(26,8),(9,10),(11,12)] := by decide +kernel
    have hx : exterior false = [(0,13),(1,5),(2,6),(3,4),(7,8),(9,10),(11,12)] := by decide +kernel
    rw [he,hx]
    simp only [respects_cons,empty,and_true]
    change _ ↔ _ ∧ g 14 = g 2 ∧ g 15 = g 2 ∧ g 16 = g 1 ∧ g 17 = g 2 ∧ g 18 = g 2 ∧ g 19 = g 1 ∧ g 20 = g 3 ∧ g 21 = g 3 ∧ g 22 = g 1 ∧ g 23 = g 1 ∧ g 24 = g 2 ∧ g 25 = g 2 ∧ g 26 = g 7
    grind
  · have he : writer true true = [(1,16),(14,15),(18,24),(6,17),(23,5),(19,22),(7,26),(20,3),(21,4),(25,2),(0,13),(14,17),(16,19),(18,15),(20,23),(22,25),(24,21),(26,10),(9,12),(11,8)] := by decide +kernel
    have hx : exterior true = [(0,13),(1,2),(3,5),(4,6),(7,10),(9,12),(11,8)] := by decide +kernel
    rw [he,hx]
    simp only [respects_cons,empty,and_true]
    change _ ↔ _ ∧ g 14 = g 4 ∧ g 15 = g 4 ∧ g 16 = g 1 ∧ g 17 = g 4 ∧ g 18 = g 4 ∧ g 19 = g 1 ∧ g 20 = g 3 ∧ g 21 = g 4 ∧ g 22 = g 1 ∧ g 23 = g 3 ∧ g 24 = g 4 ∧ g 25 = g 1 ∧ g 26 = g 7
    grind

def Agree (g h : Color ℕ) := ∀ i < 14, g i = h i

theorem exterior_transfer (a : Bool) {g h : Color ℕ} (ha : Agree g h)
    (hg : Respects (exterior a) g) : Respects (exterior a) h := by
  have hb : (exterior a).all (fun e => e.1 < 14 && e.2 < 14) = true := by
    cases a <;> decide +kernel
  intro e he
  have h := List.all_eq_true.mp hb e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← ha e.1 h.1, ← ha e.2 h.2]
  exact hg e he

def lift (a : Bool) (h : Color ℕ) (i : ℕ) :=
  if i < 14 then h i else h (project a (i-14))

theorem extend (a : Bool) {h : Color ℕ} (hc : Respects (exterior a) h) :
    Agree (lift a h) h ∧ Respects (writer a true) (lift a h) := by
  have ha : Agree (lift a h) h := fun i hi => by simp [lift,hi]
  refine ⟨ha,(suppressed a _).mpr ⟨exterior_transfer a (fun i hi => (ha i hi).symm) hc,?_⟩⟩
  intro i hi
  rw [ha _ (project_bound a ⟨i,hi⟩)]
  simp [lift,show ¬14+i < 14 by omega]

/-- Connectivity of two graphs glued only along terminals 0..13. Internal
vertices 14..26 belong to the writer and 14..71 to the child, in disjoint
copies. This is the cut formulation of connectivity used by Network. -/
def Connected (a f : Bool) (W : Wiring) : Prop :=
  ∀ g h : Color ℕ, Agree g h → Respects (writer a f) g → Respects W h →
    (∀ i < 27, g i = h 0) ∧ (∀ i < 72, h i = h 0)

theorem reject_false (a : Bool) (W : Wiring) : ¬Connected a false W := by
  intro h
  have ha : Agree failed (fun _ => false) := by
    intro i hi
    simp [failed,show i ≠ 14 by omega,show i ≠ 15 by omega]
  have hb := (h _ _ ha (false_cut a) (fun _ _ => rfl)).1 14 (by decide)
  contradiction

theorem reject_active (a f : Bool) {t : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 58 19 25 t c m) :
    ¬Connected a f (ChordChild.physical t c m) := by
  cases f
  · exact reject_false _ _
  · obtain ⟨hr,i,hi,hn⟩ := ChordChild.active_cut h a
    obtain ⟨hc,he⟩ := respects_append.mp hr
    obtain ⟨ha,hw⟩ := extend a he
    exact fun hj => hn ((hj _ _ ha hw hc).2 i (by omega))

theorem passive_status (a f : Bool) {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Passive 58 19 25 c m) :
    Connected a f (ChordChild.physical 0 c m) ↔ f = true := by
  cases f
  · exact iff_of_false (reject_false a _) (by decide)
  · refine iff_of_true ?_ rfl
    intro g k ha hg hk
    obtain ⟨he,hi⟩ := (suppressed a g).mp hg
    have hc := ChordChild.phase_connected h a
      (respects_append.mpr ⟨hk,exterior_transfer a ha he⟩)
    refine ⟨?_,hc⟩
    intro i h27
    by_cases h14 : i < 14
    · exact (ha i h14).trans (hc _ (by omega))
    · have hl : i - 14 < 13 := by omega
      have eq := hi (i-14) hl
      rw [show 14+(i-14)=i by omega] at eq
      have hb := project_bound a ⟨i-14,hl⟩
      exact eq.trans ((ha _ hb).trans (hc _ (lt_trans hb (by decide))))

end SmithOdd.SelectorWriter
