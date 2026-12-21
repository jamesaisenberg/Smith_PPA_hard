module

public import MarkerIndex

@[expose] public section

/-! The physical read inventory. A zero literal is fixed and contributes
no child contact. All nonzero literal occurrences count, including
repeated and negated occurrences. -/
namespace SmithOdd.Short.Geometry
open Undirected Pairing Pairing.Net Steps Visits Cslib.Complexity Hub
open Turing.MultiTapeTM ComputableInPolyTime
open SmithOdd.Short.Tape

variable (M : Networks) (z : Known)

def slots := ((blocks M z).flatMap inputs).map Prod.fst
def reads := (slots M z).filter (fun i => decide (i ≠ 0))
def ids := window 0 (Tape.size M z)
def occurrences (i : ℕ) := List.count i (reads M z)
def extra (i : ℕ) := occurrences M z i - 1
def n (i : ℕ) := 34 + 8 * extra M z i

theorem id_iff (i : ℕ) : i ∈ ids M z ↔ 0 < i ∧ i ≤ Tape.size M z := by
  simp [ids,window_mem]

theorem mem_slots (i : ℕ) : i ∈ slots M z ↔ ∃ b ∈ blocks M z, used b i := by
  simp only [slots,List.mem_map,List.mem_flatMap,used_iff]
  grind

theorem split_ids (i : ℕ) : i ∈ ids M z ↔
    (i = 1 ∨ i ∈ names (G M z)) ∨ i = x M z ∨ i = y M z ∨ i ∈ names (F M z) := by
  have hl := congrArg (fun w : List ℕ => i ∈ w) (totalL M z)
  have hr := congrArg (fun w : List ℕ => i ∈ w) (totalR M z)
  simp only [List.mem_cons,window_mem,zero_add] at hl hr
  rw [id_iff,hl,hr,Tape.size]
  omega

theorem slots_covered {i : ℕ} (hi : i ∈ ids M z) : i ∈ slots M z := by
  rw [mem_slots]
  have hx (j : ℕ) (h : j ∈ names (F M z) ∨ j ∈ names (G M z)) : zr j ∈ blocks M z := by
    apply List.mem_append_right
    exact List.mem_map_of_mem (by rwa [Record.names_append,List.mem_append])
  rcases (split_ids M z i).mp hi with (rfl|h)|rfl|rfl|h
  · exact ⟨finishC M z,by simp [blocks],.inr (.inr (.inr rfl))⟩
  · exact ⟨_,hx _ (.inr h),.inr (.inr (.inr rfl))⟩
  · exact ⟨beginX M z,by simp [blocks],.inr (.inr (.inr rfl))⟩
  · exact ⟨chooseY M z,by simp [blocks],.inr (.inr (.inr rfl))⟩
  · exact ⟨_,hx _ (.inl h),.inr (.inr (.inr rfl))⟩

theorem slots_bound {i : ℕ} (hi : i ∈ slots M z) : i ≤ Tape.size M z := by
  have hr : y M z ≤ Tape.size M z := by
    unfold y Tape.size spanR rightSize; omega
  have hy : ∀ i, baseX M z i → i ≤ Tape.size M z := fun i h => le_trans h hr
  have hc : ∀ i, baseC M z i → i ≤ Tape.size M z := by
    simp only [baseC,baseR,window_mem,Tape.size,spanR,rightSize]; intros; omega
  have hf : ∀ i ∈ names (F M z), i ≤ Tape.size M z := fun i h =>
    ((id_iff M z i).mp ((split_ids M z _).mpr (.inr (.inr (.inr h))))).2
  have hg : ∀ i ∈ names (G M z), i ≤ Tape.size M z := fun i h =>
    ((id_iff M z i).mp ((split_ids M z _).mpr (.inl (.inr h)))).2
  obtain ⟨b,hb,hu⟩ := (mem_slots M z i).mp hi
  simp only [blocks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hb
  rcases hb with ((rfl|rfl|rfl|rfl|rfl)|⟨g,hg',rfl⟩)|⟨j,hj,rfl⟩
  · exact hy i (awayScope M z (chooseY M z,true) (by simp [away]) _ hu)
  · apply hy
    simp only [used,beginX,Script.cold,x,y,T,A,Tape.stop] at hu
    unfold baseX y T Tape.stop; omega
  · exact hy i (awayScope M z (check M z,true) (by simp [away]) _ hu)
  · exact hc i (backScope M z (finishC M z,true) (by simp [back]) _ hu)
  · exact hy i (awayScope M z (veto M z,true) (by simp [away]) _ hu)
  · rcases hg' with ha|ha
    · exact scoped_eqs (E := fun i => i ≤ Tape.size M z) (Nat.zero_le _) (F_order M z) hy hf (wr g,true)
        (List.mem_map_of_mem ha) _ hu
    · exact scoped_eqs (E := fun i => i ≤ Tape.size M z) (Nat.zero_le _) (G_order M z) hc hg (wr g,true)
        (List.mem_map_of_mem ha) _ hu
  · simp only [used,zr,Script.hot] at hu
    rw [Record.names_append,List.mem_append] at hj
    rcases hu with rfl|rfl|rfl|rfl
    all_goals first | exact Nat.zero_le _ | exact hj.elim (hf _) (hg _)

theorem reads_iff (i : ℕ) : i ∈ reads M z ↔ i ∈ ids M z := by
  rw [reads,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => (id_iff M z i).mpr ⟨Nat.pos_of_ne_zero h.2,slots_bound M z h.1⟩,
    fun h => ⟨slots_covered M z h,((id_iff M z i).mp h).1.ne'⟩⟩

theorem occurs {i : ℕ} (hi : i ∈ ids M z) : 0 < occurrences M z i :=
  List.count_pos_iff.mpr ((reads_iff M z _).mpr hi)

theorem count_sum : ((ids M z).map (occurrences M z)).sum = (reads M z).length := by
  have he : (ids M z).toFinset = (reads M z).toFinset := by
    ext i; simp [reads_iff]
  rw [← List.sum_toFinset_count_eq_length (reads M z),←he,List.sum_toFinset _ (show (ids M z).Nodup from List.nodup_range')]
  rfl

theorem read_bounds :
    Tape.size M z ≤ (reads M z).length ∧ (reads M z).length ≤ 4*(2*Tape.size M z - 1) := by
  constructor
  · have hs : (ids M z).Subperm (reads M z) :=
      List.Nodup.subperm List.nodup_range' (fun _ h => (reads_iff M z _).mpr h)
    simpa [ids] using hs.length_le
  · refine (List.length_filter_le _ _).trans ?_
    simp only [slots,List.length_map,List.length_flatMap,Steps.inputs,List.length_cons,List.length_nil,
      List.map_const',List.sum_replicate_nat,length_blocks]
    omega

theorem rings_size :
    ((ids M z).map (n M z)).sum = 34 * Tape.size M z + 8 * ((reads M z).length - Tape.size M z) := by
  have he : (ids M z).map (occurrences M z) =
      (ids M z).map (fun i => 1 + extra M z i) :=
    List.map_congr_left (fun i hi => by have := occurs M z hi; unfold extra; omega)
  have hs := count_sum M z
  rw [he,List.sum_map_add,List.map_const',List.sum_replicate_nat,mul_one] at hs
  have hl : (ids M z).length = Tape.size M z := length_window ..
  rw [hl] at hs
  change ((ids M z).map (fun i => 34 + 8 * extra M z i)).sum = _
  simp only [List.sum_map_add,List.map_const',List.sum_replicate_nat,hl,List.sum_map_mul_left]
  omega

end SmithOdd.Short.Geometry
