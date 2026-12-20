module
public import SmithOdd.ReturnPath

/-! The return labels on all ordinary blocks. Contacts in another
variable's read project to one label. -/
@[expose] public section
namespace SmithOdd.Undirected.ReturnPath
open Network Pairing Pairing.Schedule Tape Hub Hub.ReadPlan Hub.ReadChain Hub.ReadChain.Diagram

open Grid (occ Rows)
variable {N i j u v y z : ℕ} {r : Rows}

theorem spaced (N : ℕ) (r : Rows) (y : ℕ) : Spaced (occ N r y) := by
  induction N with
  | zero => exact .nil
  | succ N ih =>
    rw [show occ (N+1) r y = occ N r y ++ Grid.indices (Grid.entries r N) y by
      simp [occ,Grid.indices,Grid.slots,List.range_succ],Spaced,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · simp only [Grid.entries,Grid.indices,List.filter_cons,List.filter_nil,beq_iff_eq]
      split_ifs <;> simp
    intro u hu v hv
    obtain ⟨i,hi,hm⟩ := Grid.occ_mem.mp hu
    simp [Grid.indices_mem,Grid.entries,Grid.left] at hv
    unfold Grid.left at hm
    omega

def projection (N : ℕ) (r : Rows) (y i : ℕ) :=
  let p := Grid.left N
  if i < 2 then 0 else if i ≤ p then mark (occ N r y) i
  else if i < p+38 then i-p else if i = p+38 then 37 else 0

theorem bounds (hu : u ∈ occ N r y) : 2 < u ∧ u+6 ≤ Grid.left N ∧ u % 2 = 1 := by
  obtain ⟨i,hi,hh⟩ := Grid.occ_mem.mp hu
  unfold Grid.left at hh ⊢; omega

theorem low (hi : 2 ≤ i) (hj : i ≤ Grid.left N) :
    projection N r y i = mark (occ N r y) i := by
  simp only [projection,ite_eq_right (not_lt.mpr hi),ite_eq_left hj]

theorem at_block (hi : 0 < i) (hn : i < 38) :
    projection N r y (Grid.left N+i) = i := by
  have := MixedGrid.big N
  simp only [projection]
  split_ifs <;> omega

theorem start_label : projection N r y 2 = level (occ N r y).length := by
  rw [low le_rfl (MixedGrid.big N)]
  exact at_start fun _ hu => (bounds hu).1.le

theorem finish_label : projection N r y (Grid.left N) = 37 := by
  rw [low (MixedGrid.big N) le_rfl]
  exact at_end fun _ hu => (bounds hu).2.1

theorem on_slot (hj : j < (occ N r y).length) (hi : i < 6) :
    projection N r y ((occ N r y)[j]+i) = baseAt ((occ N r y).length-(j+1))+i := by
  have h := bounds (List.getElem_mem hj)
  rw [low (by omega) (by omega)]
  exact on_read (spaced ..) hj hi

theorem slot_gap (hu : u ∈ occ N r y) (hv : v ∈ occ N r z) (hn : y ≠ z) :
    u+6 ≤ v ∨ v+6 ≤ u := by
  have he : u ≠ v := fun h => hn (Grid.unique (h ▸ hu) hv)
  obtain ⟨i,hi,ha⟩ := Grid.occ_mem.mp hu
  obtain ⟨j,hj,hb⟩ := Grid.occ_mem.mp hv
  unfold Grid.left at ha hb; omega

theorem constant_slot (hu : u ∈ occ N r z) (hn : z ≠ y) (hi : i < 6) :
    projection N r y (u+i) = projection N r y u := by
  obtain ⟨h1,h2,_⟩ := bounds hu
  rw [low (by omega) (by omega),low h1.le (by omega)]
  exact (gap (Nat.le_add_right _ _) (fun _ hv => by have := slot_gap hu hv hn; omega)).symm

theorem even_pair (hi : 2 ≤ i) (hn : i+1 ≤ Grid.left N) (he : i%2 = 0) :
    adjacent (occ N r y).length (projection N r y i) (projection N r y (i+1)) := by
  rw [low hi (by omega),low (by omega) hn]
  apply step_pair (spaced ..) le_rfl
  intro u hu
  have := (bounds hu).2.2
  omega

theorem flat (hj : j < N) (hn : ∀ u ∈ occ N r y,
    u+6 ≤ Grid.left j ∨ Grid.left j+23 < u)
    (h1 : Grid.left j ≤ i) (h2 : i < Grid.left j+24) :
    projection N r y i = projection N r y (Grid.left j) := by
  have ha := MixedGrid.big j
  have hb : Grid.left j + 24 ≤ Grid.left N := by unfold Grid.left; omega
  rw [low (by omega) (by omega),low ha (by omega)]
  exact (gap h1 (fun u hu => by have := hn u hu; omega)).symm

theorem pad_flat (hj : j < N) {e : Wire} (he : e ∈ Grid.pad (Grid.left j)) :
    projection N r y e.1 = projection N r y e.2 := by
  have hh : Grid.left j + 24 ≤ Grid.left N := by unfold Grid.left; omega
  have ha := MixedGrid.big j
  simp only [Grid.pad,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> simp only <;>
    rw [low (by omega) (by omega),low (by omega) (by omega)] <;>
    apply gap (by omega) <;> intro u hu <;>
    obtain ⟨i,hi,hm⟩ := Grid.occ_mem.mp hu <;> unfold Grid.left at hm ⊢ <;> omega

theorem blank_sub (n : ℕ) : blank.pairs ⊆ (exterior n).wires :=
  fun _ he => List.mem_cons_of_mem _ (monotone (Nat.zero_le n) he)

theorem projects_fixed {I : MixedGrid.Inputs} (hn : y ≠ 0)
    (ha : I.a ≠ 0) (ht : I.t ≠ 0) (hx : I.x ≠ 0) (hy : I.y = y) :
    projects (projection N r y) (MixedGrid.fixed N r I) (exterior (occ N r y).length).wires := by
  intro e he
  have hw : MixedGrid.width N - 1 = Grid.left N+39 := by
    unfold MixedGrid.width MixedGrid.count Grid.left; omega
  have hz : projection N r y (Grid.left N+39) = 0 := by
    simp only [projection]; split_ifs <;> omega
  have hp : projection N r y (Grid.left N+38) = 37 := by
    simp only [projection]; split_ifs <;> omega
  simp only [MixedGrid.fixed,MixedGrid.padding,List.mem_append] at he
  rcases he with ((he|he|he)|he)
  · rcases List.mem_cons.mp he with rfl|he
    · right; right
      change (projection N r y 2,0) ∈ _
      rw [start_label,← (shape _).1]
      exact List.mem_cons_self
    obtain rfl := List.mem_singleton.mp he
    left; exact hw.symm ▸ hz
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact .inl (pad_flat (List.mem_range.mp hi) he)
  · simp only [MixedGrid.pads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · left
      exact hp.trans (at_block (by decide : 0 < 37) (by decide)).symm
    all_goals
      right; left
      apply blank_sub
      simp only
      rw [at_block (by decide) (by decide),at_block (by decide) (by decide)]
      decide
  · obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp he
    rw [MixedGrid.occ_eq,List.mem_append] at hu
    rcases hu with hu|hu
    · have h (i : ℕ) (hi : i < 6) := constant_slot hu hn.symm hi
      simp only [signal,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl <;> left <;> simp only <;>
        first | exact (h _ (by decide)).symm | exact (h _ (by decide)).trans (h _ (by decide)).symm
    rw [MixedGrid.more_mem] at hu
    grind

end SmithOdd.Undirected.ReturnPath
