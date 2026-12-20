module
public import SmithOdd.HubRules

/-! Classify every exposure by its active rings. Index (0,0) is the
auxiliary port at s. A positive second coordinate names a free ring slot. -/
@[expose] public section

namespace SmithOdd.Hub

open SmithOdd.Ring

structure Move where
  ring : ℕ
  slot : ℕ

namespace Move

def Free (d : Move) (B : Board) : Prop :=
  d.ring ∈ B.rings ∧ d.slot < B.size d.ring ∧
    (d.slot = 0 → d.ring = 0) ∧ (d.ring = 0 → d.slot ∉ B.children)

def Valid (d : Move) (B : Board) : Prop :=
  d.Free B ∧ (d.slot = 0 ∨ d.slot % 2 = 1)

def label (d : Move) (B : Board) :=
  if d.slot = 0 then 0 else B.pos d.ring d.slot

/-- The second gap on each active ring, with zero for a passive ring. -/
def atRing (d : Move) (i : ℕ) :=
  if i = d.ring then d.slot else if i = 0 then d.ring else 0

def bits (j : ℕ) (b : Bool) (k : ℕ) := if j = 0 then Ring.alt b k else Ring.forced j k

def marks (d : Move) (b : ℕ → Bool) : Marks :=
  ⟨fun i => bits (d.atRing i) (b i),fun i => decide (d.atRing i ≠ 0)⟩

variable {d : Move} {B : Board} {i : ℕ}

theorem Free.mem (hd : d.Free B) : d.label B ∈ B.free := by
  unfold label
  split
  · exact B.zero_free
  · exact (B.pos_free hd.1 hd.2.1).mpr ⟨by assumption,fun h => hd.2.2.2 h.1 h.2⟩

theorem exists_move {x : ℕ} (hx : x ∈ B.free) : ∃ d : Move, d.Free B ∧ d.label B = x := by
  rcases (B.mem_core _).mp (B.free_core hx) with rfl|⟨i,hi,k,hk,rfl⟩
  · exact ⟨⟨0,0⟩,⟨B.root,B.zero_lt B.root,fun _ => rfl,fun _ h => B.child_ne h rfl⟩,rfl⟩
  · obtain ⟨hn,hc⟩ := (B.pos_free hi hk).mp hx
    exact ⟨⟨i,k⟩,⟨hi,hk,fun h => (hn h).elim,fun hi hc' => hc ⟨hi,hc'⟩⟩,ite_eq_right hn⟩

theorem Free.root_active (hd : d.Free B) : d.atRing 0 ≠ 0 ↔ d.label B ≠ 0 := by
  have := hd.2.2.1
  have := B.pos_ne d.ring d.slot
  unfold atRing label
  grind

theorem Free.bound (hd : d.Free B) (hi : i ∈ B.rings) : d.atRing i < B.size i := by
  unfold atRing
  split
  · subst i
    exact hd.2.1
  split
  · subst i
    exact B.bound _ ((B.mem_rings.mp hd.1).resolve_left (Ne.symm (by assumption)))
  · exact B.zero_lt hi

theorem Valid.odd (hd : d.Valid B) (i : ℕ) (hn : d.atRing i ≠ 0) :
    d.atRing i % 2 = 1 := by
  unfold atRing at *
  split at hn
  · subst i
    simp [hd.2.resolve_left hn]
  split at hn
  · subst i
    have he : 0 ≠ d.ring := by assumption
    simpa [he] using B.odd _ ((B.mem_rings.mp hd.1.1).resolve_left (Ne.symm he))
  · exact (hn rfl).elim

end Move

namespace Board

variable {B : Board} {d : Move} {a i j : ℕ} {t : Marks}

/-- A single gap at a positive position is impossible, just as one at
the entry is. The wrap edge forces opposite bits after an even shift. -/
theorem no_positive_single {n : ℕ} (he : n % 2 = 0) (hj : 0 < j) (hl : j < n)
    (m : ℕ → Bool) (hz : m 0 = !m (n-1)) (hp : m (j-1) = false)
    (h : m j = false) (hs : ∀ k, k+1 < n → k+1 ≠ j → m (k+1) = !m k) : False := by
  have left := on_interval m 0 (j-1) (fun k _ hk => hs k (by omega) (by omega)) (j-1)
    (by omega) (le_refl _)
  have right := on_interval m j (n-1) (fun k hk hl => hs k (by omega) (by omega)) (n-1)
    (by omega) (le_refl _)
  rw [h] at right
  rw [hp,hz,right,Nat.sub_zero] at left
  unfold alt at left
  split_ifs at left <;> first | contradiction | omega

/-- The entry gap is exactly the omission of the incoming link. -/
theorem gap_zero (ha : a ∈ B.free) (hi : i ∈ B.rings) :
    B.Gap a t i 0 ↔ t.link i = true := by
  have hn : B.pos i 0 ≠ a :=
    fun h => ((B.pos_free hi (B.zero_lt hi)).mp (h.symm ▸ ha)).1 rfl
  have hc : 0 ∉ B.children := fun h => B.child_ne h rfl
  simp [Gap,Vertical,hn,hc]

/-- On a child, the non-entry gap can only be the exposed vertex. -/
theorem child_gap (hd : d.Free B) (hi : i ∈ B.children)
    (k : ℕ) (hk : 0 < k) (hl : k < B.size i) :
    B.Gap (d.label B) t i k ↔ k = d.atRing i := by
  have hi0 := B.child_ne hi
  unfold Gap Vertical Move.label Move.atRing
  simp only [hi0,hk.ne',false_and,or_false,ite_false]
  by_cases hz : d.slot = 0
  · simp [hz,hk.ne']
  rw [ite_eq_right hz,B.pos_eq (B.child hi) hl hd.1 hd.2.1]
  split <;> grind

theorem classify (ha : a ∈ B.free) (hi : i ∈ B.rings) (hj : j < B.size i)
    (hg : ∀ k, 0 < k → k < B.size i → (B.Gap a t i k ↔ k = j)) :
    (∀ k, k < B.size i → B.Rule a t i k) ↔
    (t.link i = true ↔ j ≠ 0) ∧
        (if j = 0 then Passive (B.size i) (t.bit i) else TwoGaps (B.size i) j (t.bit i)) := by
  have he := B.even i hi
  have hn := B.zero_lt hi
  have hz : B.Rule a t i 0 ↔
      (t.link i = true → t.bit i 0 = false ∧ t.bit i (B.size i-1) = false) ∧
      (¬t.link i = true → t.bit i 0 = !t.bit i (B.size i-1)) := by
    rw [Rule,gap_zero ha hi]
    simp [prev]
  have hs (k : ℕ) (hk : k+1 < B.size i) : B.Rule a t i (k+1) ↔
      (k+1 = j → t.bit i (k+1) = false ∧ t.bit i k = false) ∧
      (k+1 ≠ j → t.bit i (k+1) = !t.bit i k) := by
    rw [Rule,hg _ (by omega) hk]
    simp [prev]
  constructor
  · intro hr
    obtain ⟨h0,h1⟩ := hz.mp (hr _ hn)
    have halt (k : ℕ) (hk : k+1 < B.size i) := ((hs k hk).mp (hr _ hk)).2
    by_cases h : j = 0
    · subst j
      have hal (k : ℕ) (hk : k+1 < B.size i) := halt k hk (Nat.succ_ne_zero _)
      have hne : ¬ t.link i = true := fun hh =>
        no_single_gap hn he _ (h0 hh).1 (h0 hh).2 hal
      exact ⟨iff_of_false hne (fun he => he rfl),by simpa [Passive] using And.intro (h1 hne) hal⟩
    · have hd := ((hs (j-1) (by omega)).mp (hr _ (by omega))).1 (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hd
      have hlink : t.link i = true := by_contra fun hh =>
        no_positive_single he (by omega : 0 < j) hj _ (h1 hh) hd.2 hd.1 halt
      rw [ite_eq_right h]
      exact ⟨iff_of_true hlink h,(h0 hlink).1,(h0 hlink).2,hd.2,hd.1,halt⟩
  · rintro ⟨ht,hphase⟩ k hk
    by_cases h : j = 0
    · subst j
      rw [ite_eq_left rfl] at hphase
      cases k with
      | zero => exact hz.mpr ⟨fun hh => (ht.mp hh rfl).elim,fun _ => hphase.1⟩
      | succ k => exact (hs _ hk).mpr ⟨fun he => (Nat.succ_ne_zero k he).elim,
          fun _ => hphase.2 _ hk⟩
    · rw [ite_eq_right h] at hphase
      cases k with
      | zero => exact hz.mpr ⟨fun _ => ⟨hphase.1,hphase.2.1⟩,fun hn => (hn (ht.mpr h)).elim⟩
      | succ k =>
        refine (hs _ hk).mpr ⟨?_,hphase.2.2.2.2 k hk⟩
        rintro rfl
        exact ⟨hphase.2.2.2.1,hphase.2.2.1⟩

theorem root_gap (hd : d.Free B)
    (hc : ∀ i ∈ B.children, t.link i = true ↔ d.atRing i ≠ 0)
    (k : ℕ) (hk : 0 < k) (hl : k < B.size 0) :
    B.Gap (d.label B) t 0 k ↔ k = d.atRing 0 := by
  have hv : B.Vertical t 0 k ↔ k ∈ B.children ∧ d.atRing k ≠ 0 := by
    by_cases h : k ∈ B.children
    · simp [Vertical,h,hc k h,hk.ne']
    · simp [Vertical,h,hk.ne']
  rw [Gap,hv]
  by_cases h : d.ring = 0
  · have hn : d.atRing k = 0 := by simp [Move.atRing,h,hk.ne']
    simp only [hn,ne_eq,not_true_eq_false,and_false,or_false]
    by_cases hz : d.slot = 0
    · simp [Move.label,Move.atRing,h,hz,hk.ne']
    rw [Move.label,ite_eq_right hz,B.pos_eq B.root hl hd.1 hd.2.1]
    simp [Move.atRing,h]
  · have hr := (B.mem_rings.mp hd.1).resolve_left h
    have hz : d.slot ≠ 0 := fun he => h (hd.2.2.1 he)
    rw [Move.label,ite_eq_right hz,B.pos_eq B.root hl hd.1 hd.2.1]
    unfold Move.atRing
    grind

def Phase (B : Board) (d : Move) (t : Marks) (i : ℕ) : Prop :=
  (t.link i = true ↔ d.atRing i ≠ 0) ∧
  if d.atRing i = 0 then Passive (B.size i) (t.bit i)
  else TwoGaps (B.size i) (d.atRing i) (t.bit i)

theorem rules_phase (hd : d.Free B) :
    B.Rules (d.label B) t ↔ ∀ i ∈ B.rings, B.Phase d t i := by
  have child_phase (i : ℕ) (hi : i ∈ B.children) :
      (∀ k, k < B.size i → B.Rule (d.label B) t i k) ↔ B.Phase d t i :=
    classify hd.mem (B.child hi) (hd.bound (B.child hi)) (child_gap hd hi)
  constructor
  · intro h
    have hc (i : ℕ) (hi : i ∈ B.children) := (child_phase i hi).mp (h.2 _ (B.child hi))
    intro i hi
    rcases B.mem_rings.mp hi with rfl|hi
    · exact (classify hd.mem B.root (hd.bound B.root)
        (root_gap hd (fun i hi => (hc i hi).1))).mp (h.2 _ B.root)
    · exact hc i hi
  · intro hp
    refine ⟨(hp _ B.root).1.trans hd.root_active,?_⟩
    intro i hi
    rcases B.mem_rings.mp hi with rfl|hi
    · exact (classify hd.mem B.root (hd.bound B.root)
        (root_gap hd (fun i hi => (hp i (B.child hi)).1))).mpr (hp _ B.root)
    · exact (child_phase _ hi).mpr (hp _ (B.child hi))

theorem Rules.valid (hd : d.Free B) (h : B.Rules (d.label B) t) : d.Valid B := by
  refine ⟨hd,or_iff_not_imp_left.mpr ?_⟩
  intro hn
  have hs := ((rules_phase hd).mp h d.ring hd.1).2
  rw [show d.atRing d.ring = d.slot by simp [Move.atRing],ite_eq_right hn] at hs
  exact ((twoGaps_iff (B.even _ hd.1) (Nat.pos_of_ne_zero hn) hd.2.1 _).mp hs).1

theorem Rules.bits (hd : d.Free B) (h : B.Rules (d.label B) t) (hi : i ∈ B.rings)
    (k : ℕ) (hk : k < B.size i) :
    t.bit i k = (d.marks (fun r => t.bit r 0)).bit i k := by
  change _ = Move.bits _ _ k
  have hs := ((rules_phase hd).mp h i hi).2
  unfold Move.bits
  by_cases hn : d.atRing i = 0
  · rw [ite_eq_left hn] at hs ⊢
    exact (passive_iff (B.zero_lt hi) (B.even _ hi) _).mp hs k hk
  · rw [ite_eq_right hn] at hs ⊢
    exact ((twoGaps_iff (B.even _ hi) (Nat.pos_of_ne_zero hn) (hd.bound hi) _).mp hs).2 k hk

theorem Rules.links (hd : d.Free B) (h : B.Rules (d.label B) t) (hi : i ∈ B.rings) :
    t.link i = (d.marks (fun r => t.bit r 0)).link i := by
  rw [Bool.eq_iff_iff]
  exact ((rules_phase hd).mp h i hi).1.trans decide_eq_true_iff.symm

theorem marks_rules (hd : d.Valid B) (b : ℕ → Bool) :
    B.Rules (d.label B) (d.marks b) := by
  apply (rules_phase hd.1).mpr
  intro i hi
  refine ⟨decide_eq_true_iff,?_⟩
  by_cases h : d.atRing i = 0
  · rw [ite_eq_left h,passive_iff (B.zero_lt hi) (B.even _ hi)]
    intro k _
    simp [Move.marks,Move.bits,h]
  · rw [ite_eq_right h,twoGaps_iff (B.even _ hi) (Nat.pos_of_ne_zero h) (hd.1.bound hi)]
    exact ⟨hd.odd _ h,fun _ _ => ite_eq_right h⟩

end Board
end SmithOdd.Hub
