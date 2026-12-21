module

public import ProgramOpen

@[expose] public section
/-! Off the open ring, every signal sees exactly its prescribed phase.
At extra reads of the open ring, the colors agree with its terminal stream. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape
variable {M : Networks} {z : Known} {i j : ℕ} {w h C v d : Color ℕ}
  {s : Schedule.Bank} {F D : ℕ → Color ℕ} {b : ℕ → Bool} {q : Read}

theorem signal_move {p k : ℕ} {a : Bool} (hk : 0 < k) (hu : k+5 < 24)
    (hw : Respects (signal k a) w) (hh : ∀ t, 0 < t → t < 24 → d (p+t) = w t) :
    Respects (signal (p+k) a) d := by
  rw [signal_iff] at hw ⊢
  simp only [Nat.add_assoc]
  simp only [hh k hk (by omega),hh (k+1) (by omega) (by omega),hh (k+2) (by omega) (by omega),
    hh (k+3) (by omega) (by omega),hh (k+4) (by omega) (by omega),hh (k+5) (by omega) hu]
  exact hw

theorem main_data (hw : Exterior M z i v w) (hd : Pieces M z i C w D d)
    (hq : q ∈ atKey M z (owner M z i)) (hn : q.2.1 ≠ i) (hi : i ∈ ids M z) :
    Respects (raw v q) d := by
  have hh (k) (h1 : 0 < k) (h2 : k < 24) : d (offset M z i+k) = w k :=
    (hd.main _ h1 h2.le).trans (ite_eq_right h2.ne)
  unfold Exterior at hw
  simp only [atKey,four,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact signal_move (by decide) (by decide) hw.first hh
  · exact signal_move (by decide) (by decide) hw.second hh
  · exact signal_move (by decide) (by decide) hw.third hh
  · exact (hn (congrArg Prod.fst (resolved M z hi).1)).elim

theorem extra_data (hd : Pieces M z i C w D d)
    (hp : ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C v w h j (F j) (D j))
    (hj : j ∈ keys M z) (hne : j ≠ owner M z i) (hq : q ∈ atKey M z j) :
    ReadOK i v h d q := by
  refine ((hp _ hj hne).patch q hq).congr ?_
  intro k hk
  have ha : Slots.left M z j < q.1 ∧ q.1 ≤ Slots.left M z j + 19 := by
    simp only [atKey,four,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> simp
  rw [group,List.mem_range'_1] at hk
  exact hd.rest j hj hne k (by omega) (by omega)

theorem data_open (hi : i ∈ ids M z) (hw : Exterior M z i (assignment M z b) w)
    (hd : Pieces M z i C w D d)
    (hp : ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C (assignment M z b) w h j (F j) (D j)) :
    Respects (neutral M z) d ∧
    (∀ j ∈ ids M z, j ≠ i → responses M z j (b (mark M z j)) d) ∧
    stream (offset M z i) d (others M z i) = stream (offset M z i) h (others M z i) := by
  have hu (j) (hne : j ≠ i) (q) (hq : q ∈ channel M z j) :
      Respects (raw (assignment M z b) q) d := by
    obtain ⟨hmem,heq⟩ := List.mem_filter.mp hq
    have hn : q.2.1 ≠ i := (beq_iff_eq.mp heq).trans_ne hne
    obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp hmem
    by_cases he : r = owner M z i
    · subst r; exact main_data hw hd ha hn hi
    have hy := extra_data hd hp hr he ha
    rwa [ReadOK,ite_eq_right hn] at hy
  refine ⟨?_,fun j hj hn => (raw_channel hj b d).mp ((flat_respects ..).mpr (hu j hn)),?_⟩
  · rw [neutral,respects_append,spacers,respects_append,flat_respects]
    refine ⟨⟨?_,?_⟩,?_⟩
    · have ha : d 2 = rim M z i C w 2 := hd.left 4 (by simp [keys,Slots.table])
      simp [hd.one,ha,hd.zero,hd.last,Respects]
    · intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact (hd.right _ hj).trans (hd.pad _ hj).symm
    intro q hq
    have hh := hu 0 (id_iff M z i |>.mp hi).1.ne _ hq
    have he : q.2.1 = 0 := beq_iff_eq.mp (List.mem_filter.mp hq).2
    simpa [raw,Block.read,he,assignment,fixedData] using hh
  · apply List.map_eq_map_iff.mpr
    intro k hk
    rw [(cable_bag ..).mem_iff] at hk
    obtain ⟨q,hq,hk⟩ := List.mem_flatMap.mp hk
    have hm := (ordered M z hi).mem_iff.mp (List.mem_cons_of_mem _ hq)
    obtain ⟨hmem,heq⟩ := List.mem_filter.mp hm
    obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp hmem
    have he : r ≠ owner M z i := by
      rintro rfl
      have hh := atKey_bound M z ha
      change offset M z i < q.1 ∧ q.1 < offset M z i+26 at hh
      rw [others,List.mem_append,List.mem_reverse] at hq
      rcases hq with hq|hq
      · exact (not_lt_of_ge hh.1.le) (of_decide_eq_true (List.mem_filter.mp hq).2)
      · exact (not_lt_of_ge hh.2.le) (of_decide_eq_true (List.mem_filter.mp hq).2)
    have hh := extra_data hd hp hr he ha
    rw [ReadOK,ite_eq_left (beq_iff_eq.mp heq)] at hh
    exact hh _ hk
end SmithOdd.Short.Geometry
