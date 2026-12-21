module
public import SmithOdd.SealHole
public import SmithOdd.HubAcceptance

/-! From arbitrary tours to ring phases, including the case where the
internal chord itself is missing. No assumption on the pairing other
than the designated wire before sealing. -/

@[expose] public section
namespace SmithOdd.Hub
open SmithOdd.Ring ChordParity

namespace Seal
variable {P : Paired} {k l : ℕ} (hk : k ∈ P.B.children)
    (hh : ChordParity.Layout (P.B.size k) l (l+6))
    (pair : P.mate (P.B.pos k l) = P.B.pos k (l+6))

local notation "D" => atChild P k l (l+6) hk hh pair

/-- Keep only the non-chord edges of an omission set. -/
def restrictTo (B : Board) (s : State) (x y : ℕ) : Prop :=
  s.missing x y ∧ B.core.toSimpleGraph.Adj x y

theorem records {c : Code} :
    P.B.Records (P.B.read c) (restrictTo P.B (state c)) := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h.2.symm⟩,?_,?_⟩
  · exact SimpleGraph.Adj.symm (G := (Cslib.Complexity.Graph.mk [] c.2).toSimpleGraph) h.1
  · intro i hi v hv
    exact (and_iff_left (P.B.ring_adj hi hv)).trans
      (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).symm
  · intro i hi
    exact (and_iff_left (P.B.link_adj hi)).trans
      (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).symm

theorem atLeft : (D).a = P.B.pos k l := Paired.base_port _
theorem atRight : (D).b = P.B.pos k (l+6) := by
  change Paired.base (Paired.port (P.mate (Paired.base (Paired.port (P.B.pos k l))))) = _
  rw [Paired.base_port,Paired.base_port,pair]

theorem covered_elsewhere {s : State} (hs : s.Valid (D).wiring.layout)
    {x : ℕ} (hx : x ∈ P.B.core.vertices) (ha : x ≠ (D).a) (hb : x ≠ (D).b) :
    Covered (restrictTo P.B s) ((D).wiring.attach s.port) x := by
  have H := hs.2.1
  refine ⟨fun e y h => H.uncovered y (by rw [show (D).wiring.layout.attach s.port = x from e.symm]; exact h.1),?_⟩
  intro hn
  obtain ⟨y,hy,hu⟩ := H.cover x (P.layout_core.mpr hx) hn
  obtain ⟨hx',hy',he⟩ := H.internal hy
  have h := ((D).core_adj hx' hy').mp he
  exact ⟨y,⟨hy,(P.layout_adj hx (P.layout_core.mp hy')).mp
    (h.resolve_right (by tauto))⟩,fun z hz => hu z hz.1⟩

theorem gap_at_tip {c : Code} (hs : (state c).Valid (D).wiring.layout)
    (hm : (state c).missing (D).a (D).b)
    {v : ℕ} (hv : v = l ∨ v = l+6) :
    ChordParity.Gap v ((P.B.read c).bit k) := by
  have ht := P.B.child hk
  have hv' := hh.inside
  have hl := hh.left
  have hb : v < P.B.size k := by omega
  have hn : v ≠ 0 := by omega
  have empty (y : ℕ) (he : restrictTo P.B (state c) (P.B.pos k v) y) : False := by
    have no : ¬P.B.core.toSimpleGraph.Adj (D).a (D).b := (D).missing
    rcases hv with rfl|rfl
    · rw [← atLeft hk hh pair] at he
      exact no ((hs.2.1.partner he.1 hm) ▸ he.2)
    · rw [← atRight hk hh pair] at he
      exact no ((hs.2.1.partner he.1 (hs.2.1.symm hm)) ▸ he.2.symm)
  have R := records (P := P) (c := c)
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [show v-1 = P.B.prev k v by simp [Board.prev,hn]] at h
    have hx := (R.horiz _ ht _ (P.B.prev_lt hb)).mpr h
    rw [P.B.next_prev hb] at hx
    exact empty _ (R.symm hx)
  · exact Bool.eq_false_iff.mpr fun h => empty _ ((R.horiz _ ht _ hb).mpr h)

private theorem four_gaps {n a b j : ℕ} {m : ℕ → Bool} {g : Prop}
    (H : ChordParity.Layout n a b) (h1 : a < j) (h2 : j < b)
    (ha : ChordParity.Gap a m) (hb : ChordParity.Gap b m) (hj : ChordParity.Gap j m)
    (h : ∀ i, i+1 < n → i+1 ≠ a → i+1 ≠ b → i+1 ≠ j → m (i+1) = !m i)
    (hz : (g → m 0 = false ∧ m (n-1) = false) ∧ (¬g → m 0 = !m (n-1))) :
    g ∧ Active n a b j true m := by
  obtain ⟨he,hl,hr,_,hi⟩ := H
  have hl' := on_interval m 0 (a-1) (fun i _ hi => h i (by omega) (by omega)
    (by omega) (by omega)) (a-1) (by omega) le_rfl
  have hr' := on_interval m b (n-1) (fun i _ hi => h i (by omega) (by omega)
    (by omega) (by omega)) (n-1) (by omega) le_rfl
  rw [ha.1,alt,ite_eq_left (by omega)] at hl'
  rw [hb.2,alt,ite_eq_left (by omega)] at hr'
  have hg : g := by
    by_contra hn
    have hne := hz.2 hn
    simp [← hl',hr'] at hne
  exact ⟨hg,(hz.1 hg).1,(hz.1 hg).2,ha,hb,hj,h⟩

/-- The marked board obeys the usual alternation rules at every
position other than the two tips. -/
theorem off_tips {c : Code} (hs : (state c).Valid (D).wiring.layout)
    {d : Move} (hd : d.Free P.B)
    (he : (D).wiring.attach (state c).port = d.label P.B)
    {i v : ℕ} (hi : i ∈ P.B.rings) (hv : v < P.B.size i)
    (hne : i = k → v ≠ l ∧ v ≠ l+6) :
    P.B.Rule (d.label P.B) (P.B.read c) i v := by
  have ht := P.B.child hk
  have hr := hh.inside
  apply ((records (P := P) (c := c)).rule_iff hd.mem hi hv).mp
  rw [← he]
  apply covered_elsewhere hk hh pair hs (P.B.pos_mem hi hv)
  · rw [atLeft hk hh pair,ne_eq,P.B.pos_eq hi hv ht (by omega : l < P.B.size k)]
    exact fun h => (hne h.1).1 h.2
  · rw [atRight hk hh pair,ne_eq,P.B.pos_eq hi hv ht hr]
    exact fun h => (hne h.1).2 h.2

theorem forced_child {c : Code} (hs : (state c).Valid (D).wiring.layout)
    (hm : (state c).missing (D).a (D).b)
    {j : ℕ} (h1 : l < j) (h2 : j < l+6)
    (he : (D).wiring.attach (state c).port = P.B.pos k j) :
    (P.B.read c).link k = true ∧
      Active (P.B.size k) l (l+6) j true ((P.B.read c).bit k) := by
  have ht := P.B.child hk
  have hn := P.B.child_ne hk
  have hr := hh.inside
  have hl := hh.left
  let d : Move := ⟨k,j⟩
  have hd : d.Free P.B := ⟨ht,by change j < P.B.size k; omega,fun e => by change j = 0 at e; omega,
    fun e => (hn e).elim⟩
  have he' : (D).wiring.attach (state c).port = d.label P.B :=
    he.trans (ite_eq_right (by change j ≠ 0; omega)).symm
  have rule (v : ℕ) (hv : v < P.B.size k) (hva : v ≠ l) (hvb : v ≠ l+6) :=
    off_tips hk hh pair hs hd he' ht hv (fun _ => ⟨hva,hvb⟩)
  have gap (v : ℕ) (hv : 0 < v) (hb : v < P.B.size k) :
      P.B.Gap (d.label P.B) (P.B.read c) k v ↔ v = j := by
    rw [Board.child_gap hd hk _ hv hb]
    simp [d,Move.atRing]
  apply four_gaps hh h1 h2 (gap_at_tip hk hh pair hs hm (.inl rfl))
    (gap_at_tip hk hh pair hs hm (.inr rfl))
  · have h := (rule j (by omega) (by omega) (by omega)).1
      ((gap j (by omega) (by omega)).mpr rfl)
    simpa [ChordParity.Gap,Board.prev,show j ≠ 0 by omega] using h.symm
  · intro i hi hia hib hij
    have h := (rule (i+1) hi hia hib).2 (mt (gap (i+1) (by omega) hi).mp hij)
    simpa [Board.prev] using h
  · have h := rule 0 (by omega) (by omega) (by omega)
    rw [Board.Rule, Board.gap_zero hd.mem ht] at h
    simpa [Board.prev] using h

/-- On a missing-chord exit the only active rings are the root
and the child carrying the chord. -/
theorem rest_phases {c : Code} (hs : (state c).Valid (D).wiring.layout)
    (hm : (state c).missing (D).a (D).b)
    {j : ℕ} (h1 : l < j) (h2 : j < l+6)
    (he : (D).wiring.attach (state c).port = P.B.pos k j) :
    ∀ i ∈ P.B.rings, i ≠ k → P.B.Phase ⟨k,j⟩ (P.B.read c) i := by
  have ht := P.B.child hk
  have hn := P.B.child_ne hk
  have hr := hh.inside
  let d : Move := ⟨k,j⟩
  have hd : d.Free P.B := ⟨ht,by change j < P.B.size k; omega,fun e => by change j = 0 at e; omega,
    fun e => (hn e).elim⟩
  have he' : (D).wiring.attach (state c).port = d.label P.B :=
    he.trans (ite_eq_right (by change j ≠ 0; omega)).symm
  have rule (i : ℕ) (hi : i ∈ P.B.rings) (hn : i ≠ k) (v : ℕ) (hv : v < P.B.size i) :=
    off_tips hk hh pair hs hd he' hi hv (fun e => (hn e).elim)
  have child (i : ℕ) (hi : i ∈ P.B.children) (hne : i ≠ k) :
      P.B.Phase d (P.B.read c) i :=
    (Board.classify hd.mem (P.B.child hi) (hd.bound (P.B.child hi))
      (Board.child_gap hd hi)).mp (rule i (P.B.child hi) hne)
  intro i hi hne
  rcases P.B.mem_rings.mp hi with rfl|hi
  · have links (i : ℕ) (hi : i ∈ P.B.children) :
        (P.B.read c).link i = true ↔ d.atRing i ≠ 0 := by
      by_cases hh' : i = k
      · subst i
        exact iff_of_true (forced_child hk hh pair hs hm h1 h2 he).1
          (by simp [d,Move.atRing,show j ≠ 0 by omega])
      exact (child i hi hh').1
    exact (Board.classify hd.mem P.B.root (hd.bound P.B.root)
      (Board.root_gap hd links)).mp (rule 0 P.B.root hne)
  · exact child i hi hne

/-- Standard output of the board with the bits on ring k replaced by
the four-gap pattern and the chord adjoined to the omission set. -/
def extraMarks (k l j : ℕ) (b : ℕ → Bool) : Marks :=
  let t := (Move.mk k j).marks b
  ⟨fun i => if i = k then fourForced l (l+6) j else t.bit i,t.link⟩

def extra (B : Board) (k l j : ℕ) (b : ℕ → Bool) : State :=
  let m := (state (B.write (B.pos k j) (extraMarks k l j b))).missing
  ⟨Paired.port (B.pos k j),fun x y => m x y ∨
    (x = B.pos k l ∧ y = B.pos k (l+6)) ∨ (x = B.pos k (l+6) ∧ y = B.pos k l)⟩

theorem omitted_state {c : Code} (hs : (state c).Valid (D).wiring.layout)
    (hm : (state c).missing (D).a (D).b) :
    ∃ j, (j = l+1 ∨ j = l+3 ∨ j = l+5) ∧
      state c = extra P.B k l j (fun i => (P.B.read c).bit i 0) := by
  obtain ⟨j,hj,he⟩ : ∃ j, (j = l+1 ∨ j = l+3 ∨ j = l+5) ∧
      (D).wiring.attach (state c).port = P.B.pos k j := by
    rcases chord_hole hk hh pair hs hm with h|h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨_,.inr (.inr rfl),h⟩
  have h1 : l < j := by omega
  have h2 : j < l+6 := by omega
  obtain ⟨hl,ha⟩ := forced_child hk hh pair hs hm h1 h2 he
  have hf := ((omitted_iff hh).mp ha).2.2.2
  have ho := rest_phases hk hh pair hs hm h1 h2 he
  let d : Move := ⟨k,j⟩
  let b := fun i => (P.B.read c).bit i 0
  have hr := hh.inside
  have hd : d.Free P.B := ⟨P.B.child hk,by change j < P.B.size k; omega,
    fun e => by change j = 0 at e; omega,fun e => (P.B.child_ne hk e).elim⟩
  have hbits (i : ℕ) (hi : i ∈ P.B.rings) (v : ℕ) (hv : v < P.B.size i) :
      (P.B.read c).bit i v = (extraMarks k l j b).bit i v := by
    change _ = (if i = k then fourForced l (l+6) j else (d.marks b).bit i) v
    split
    · subst i; exact hf v hv
    have hs' := (ho i hi (by assumption)).2
    change (if d.atRing i = 0 then _ else _) at hs'
    change _ = Move.bits (d.atRing i) (b i) v
    unfold Move.bits
    by_cases hz : d.atRing i = 0
    · rw [ite_eq_left hz] at hs' ⊢
      exact (SmithOdd.Ring.passive_iff (P.B.zero_lt hi) (P.B.even _ hi) _).mp hs' v hv
    · rw [ite_eq_right hz] at hs' ⊢
      exact ((twoGaps_iff (P.B.even _ hi) (Nat.pos_of_ne_zero hz) (hd.bound hi) _).mp hs').2 v hv
  have hlinks (i : ℕ) (hi : i ∈ P.B.rings) :
      (P.B.read c).link i = (extraMarks k l j b).link i := by
    change _ = decide (d.atRing i ≠ 0)
    by_cases h : i = k
    · subst i
      simp [hl,d,Move.atRing,show j ≠ 0 by omega]
    rw [Bool.eq_iff_iff]
    exact (ho i hi h).1.trans decide_eq_true_iff.symm
  have hrest := (records (P := P) (c := c)).equal
    (P.B.records_write (P.B.pos k j) (extraMarks k l j b)) hbits hlinks
  have hp : (state c).port = Paired.port (P.B.pos k j) := by
    have hport : (state c).port ∈ P.ports := List.mem_toFinset.mp ((D).port_iff.mp hs.1).1
    obtain ⟨u,_,hu⟩ := List.mem_map.mp hport
    change Paired.base (state c).port = _ at he
    rw [← hu,Paired.base_port] at he
    rw [← hu, he]
  refine ⟨j,hj,congrArg₂ State.mk hp ?_⟩
  funext x y
  apply propext
  change _ ↔ (state (P.B.write (P.B.pos k j) (extraMarks k l j b))).missing x y ∨ _
  rw [← hrest,← atLeft hk hh pair,← atRight hk hh pair]
  constructor
  · intro h
    obtain ⟨hx,hy,hadj⟩ := hs.2.1.internal h
    exact ((D).core_adj hx hy).mp hadj |>.imp_left fun e =>
      ⟨h,(P.layout_adj (P.layout_core.mp hx) (P.layout_core.mp hy)).mp e⟩
  · rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.1
    · exact hm
    · exact hs.2.1.symm hm

/-- It suffices to supply a disconnection certificate for the three
explicit rows for every setting of the other rings. This is the
connectivity obligation in the selector proof. -/
def Cuts : Prop :=
  ∀ j, j = l+1 ∨ j = l+3 ∨ j = l+5 → ∀ b,
    let r := extra P.B k l j b
    ¬(D).wiring.layout.CoreJoined r.port r.missing

/-- After ruling out the three new rows, acceptance is exactly the
ordinary board test with its two chord tips excluded. -/
theorem board_iff (cut : Cuts hk hh pair) (c : Code) :
    (state c).Valid (D).wiring.layout ↔
      ∃ d : Move, ∃ b, d.Valid P.B ∧ P.Accepts d b ∧
        d.label P.B ≠ P.B.pos k l ∧ d.label P.B ≠ P.B.pos k (l+6) ∧
        state c = state (d.write P.B b) := by
  have hleft : (D).i = Paired.port (P.B.pos k l) := rfl
  have hright : (D).j = Paired.port (P.B.pos k (l+6)) := by
    change Paired.port (P.mate (Paired.base (Paired.port (P.B.pos k l)))) = _
    rw [Paired.base_port,pair]
  have label (d : Move) (b : ℕ → Bool) :
      (state (d.write P.B b)).port = Paired.port (d.label P.B) := rfl
  constructor
  · intro hs
    have hkeep : ¬(state c).missing (D).a (D).b := by
      intro hm
      obtain ⟨j,hj,he⟩ := omitted_state hk hh pair hs hm
      have hv := hs.2.2
      rw [he] at hv
      exact cut j hj _ hv
    obtain ⟨hbase,h1,h2⟩ := ((D).valid_iff _).mp ⟨hs,hkeep⟩
    obtain ⟨d,b,hd,ha,he⟩ := P.classify_state hbase
    rw [he,label,hleft,ne_eq,Paired.port_inj] at h1
    rw [he,label,hright,ne_eq,Paired.port_inj] at h2
    exact ⟨d,b,hd,ha,h1,h2,he⟩
  · rintro ⟨d,b,hd,ha,h1,h2,he⟩
    rw [he]
    refine (((D).valid_iff _).mpr ⟨(P.valid_write_iff hd.1 b).mpr ⟨hd,ha⟩,?_,?_⟩).1
    · rw [label,hleft,ne_eq,Paired.port_inj]; exact h1
    · rw [label,hright,ne_eq,Paired.port_inj]; exact h2

end Seal
end SmithOdd.Hub
