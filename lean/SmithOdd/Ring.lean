module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
On an even ring, m i says edge i to i+1 is omitted. A gap is a vertex where
neither incident edge is omitted. All other vertices meet exactly one omission.
-/
namespace SmithOdd.Ring

def alt (b : Bool) (i : ℕ) : Bool := if i % 2 = 0 then b else !b

@[simp] theorem alt_zero (b : Bool) : alt b 0 = b := by simp [alt]

theorem alt_succ (b : Bool) (i : ℕ) : alt b (i+1) = !alt b i := by
  unfold alt
  split_ifs <;> first | omega | simp

theorem alt_false_iff (i : ℕ) : alt false i = false ↔ i % 2 = 0 := by
  unfold alt
  split <;> simp_all

theorem on_interval (m : ℕ → Bool) (l r : ℕ)
    (h : ∀ i, l ≤ i → i < r → m (i+1) = !m i)
    (k : ℕ) (hk : l ≤ k) (hr : k ≤ r) :
    m k = alt (m l) (k-l) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hle ih =>
    rw [h k hle hr, ih (by omega), show k+1-l = k-l+1 by omega, alt_succ]

def Passive (n : ℕ) (m : ℕ → Bool) : Prop :=
  m 0 = (!m (n-1)) ∧ ∀ i, i+1 < n → m (i+1) = !m i

theorem passive_iff {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) (m : ℕ → Bool) :
    Passive n m ↔ ∀ i, i < n → m i = alt (m 0) i := by
  constructor
  · intro h i hi
    simpa using on_interval m 0 (n-1) (fun k _ hk => h.2 k (by omega)) i
      (Nat.zero_le _) (by omega)
  · intro h
    constructor
    · rw [h (n-1) (by omega)]
      simp [alt, show (n-1)%2 ≠ 0 by omega]
    · intro i hi
      rw [h (i+1) hi, h i (by omega), alt_succ]

theorem no_single_gap {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) (m : ℕ → Bool)
    (hz : m 0 = false) (hend : m (n-1) = false)
    (h : ∀ i, i+1 < n → m (i+1) = !m i) : False := by
  have hm := on_interval m 0 (n-1) (fun i _ hi => h i (by omega)) (n-1)
    (Nat.zero_le _) (le_refl _)
  rw [hend, hz, Nat.sub_zero] at hm
  have := (alt_false_iff _).mp hm.symm
  omega

def TwoGaps (n j : ℕ) (m : ℕ → Bool) : Prop :=
  m 0 = false ∧ m (n-1) = false ∧ m (j-1) = false ∧ m j = false ∧
    ∀ i, i+1 < n → i+1 ≠ j → m (i+1) = !m i

def forced (j i : ℕ) : Bool :=
  if i < j then alt false i else alt false (i-j)


/-- Classification including existence and uniqueness, even for adjacent gaps. -/
theorem twoGaps_iff {n j : ℕ} (he : n % 2 = 0) (hj : 0 < j) (hjn : j < n)
    (m : ℕ → Bool) :
    TwoGaps n j m ↔ j % 2 = 1 ∧ ∀ i, i < n → m i = forced j i := by
  constructor
  · rintro ⟨hz, _, hleft, hright, h⟩
    have left : ∀ i, i < j → m i = alt false i := by
      intro i hi
      simpa [hz] using on_interval m 0 (j-1) (fun k _ hk => h k (by omega) (by omega))
        i (Nat.zero_le _) (by omega)
    have odd := (alt_false_iff (j-1)).mp ((left _ (by omega : j-1 < j)).symm.trans hleft)
    refine ⟨by omega, ?_⟩
    intro i hi
    unfold forced
    split
    · exact left _ (by assumption)
    · rw [on_interval m j (n-1) (fun k hk hl => h k (by omega) (by omega))
        i (by omega) (by omega), hright]
  · rintro ⟨hodd, hm⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [forced, hj] using hm 0 (by omega)
    · rw [hm _ (by omega), forced, ite_eq_right (by omega), alt_false_iff]
      omega
    · rw [hm _ (by omega), forced, ite_eq_left (by omega), alt_false_iff]
      omega
    · simp [hm j hjn, forced]
    · intro i hi hne
      rw [hm _ hi, hm i (by omega)]
      by_cases hlt : i+1 < j
      · simp [forced, hlt, show i < j by omega, alt_succ]
      · simp [forced, hlt, show ¬i < j by omega, show i+1-j = i-j+1 by omega, alt_succ]

end SmithOdd.Ring

namespace SmithOdd.Ring

/-- An undirected wire stored in increasing order. -/
abbrev HasWire := ℕ → ℕ → Prop

/-- Rows indexed by the even coordinate just reached. The indices 0 and n
stand for the initial and final alternating phases. -/
def row (n k : ℕ) : HasWire := fun u v =>
  if k = 0 then
    (u = 0 ∧ v = n-1) ∨ (u%2 = 1 ∧ v = u+1 ∧ v < n)
  else if k = n then
    (u%2 = 0 ∧ v = u+1 ∧ v < n)
  else
    (u = 0 ∧ v = k) ∨ (u = 1 ∧ v = n-1) ∨
    (v = u+1 ∧ 2 ≤ u ∧ v < n ∧
      ((u%2 = 0 ∧ v < k) ∨ (u%2 = 1 ∧ k < u)))

/-- Surviving edges with neither endpoint a gap. The wrap edge always
hits zero. The remaining edges are determined by the omission bit. -/
def intact (n j : ℕ) : HasWire := fun u v =>
  0 < u ∧ u ≠ j ∧ v ≠ j ∧ v = u+1 ∧ v < n ∧ forced j u = false

theorem intact_iff (n j u v : ℕ) (hj : j % 2 = 1) :
    intact n j u v ↔ 0 < u ∧ u ≠ j ∧ v ≠ j ∧ v = u+1 ∧ v < n ∧
      ((u < j ∧ u%2 = 0) ∨ (j < u ∧ u%2 = 1)) := by
  unfold intact forced
  split <;> rw [alt_false_iff] <;> omega

/-- Contract the two paths through the gaps, or the *single* such path
when the gaps touch. This is in addition to the virtual wire from 0 to j. -/
def bridged (n j : ℕ) : HasWire := fun u v =>
  if j = 1 then u = 2 ∧ v = n-1
  else if j = n-1 then u = 1 ∧ v = n-2
  else (u = 1 ∧ v = n-1) ∨ (u = j-1 ∧ v = j+1)

def exitRow (n j : ℕ) : HasWire := fun u v =>
  (u = 0 ∧ v = j) ∨ intact n j u v ∨ bridged n j u v

def shared (n j : ℕ) : HasWire := fun u v =>
  intact n j u v ∨ (1 < j ∧ j < n-1 ∧ u = 1 ∧ v = n-1)

def oldMate (n j : ℕ) := if j = 1 then n-1 else j-1
def newMate (n j : ℕ) := if j = n-1 then 1 else j+1

def joins (a b : ℕ) : HasWire := fun u v =>
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

theorem four_distinct {n j : ℕ} (hn : 6 ≤ n) (h : 0 < j) (hl : j < n) :
    let x := oldMate n j
    let y := newMate n j
    0 < x ∧ 0 < y ∧ x ≠ j ∧ y ≠ j ∧ x ≠ y ∧ x < n ∧ y < n := by
  simp only [oldMate, newMate]
  split_ifs <;> omega


set_option maxHeartbeats 1500000

/-- The actual preceding row pairs zero with x, and j with y. -/
theorem before {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1)
    (hl : j < n) (u v : ℕ) (huv : u < v) :
    row n (j-1) u v ↔ shared n j u v ∨ (u = 0 ∧ v = oldMate n j) ∨
      joins j (newMate n j) u v := by
  unfold row shared oldMate newMate joins
  rw [intact_iff n j u v hj]
  grind

/-- The next row pairs zero with y, and j with x. -/
theorem after {n j : ℕ} (hn : 6 ≤ n) (he : n%2 = 0) (hj : j%2 = 1)
    (hl : j < n) (u v : ℕ) (huv : u < v) :
    row n (j+1) u v ↔ shared n j u v ∨ (u = 0 ∧ v = newMate n j) ∨
      joins j (oldMate n j) u v := by
  unfold row shared oldMate newMate joins
  rw [intact_iff n j u v hj]
  grind

/-- The suppressed ring pairs zero with j, and x with y.
No other edges change. -/
theorem third {n j : ℕ} (hn : 6 ≤ n) (hj : 0 < j)
    (hl : j < n) (u v : ℕ) (huv : u < v) :
    exitRow n j u v ↔ shared n j u v ∨ (u = 0 ∧ v = j) ∨
      joins (oldMate n j) (newMate n j) u v := by
  unfold exitRow shared bridged oldMate newMate joins
  by_cases hi : intact n j u v
  · simp [hi]
  · simp only [hi, false_or]
    grind

end SmithOdd.Ring
