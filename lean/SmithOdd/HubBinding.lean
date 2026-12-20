module
public import SmithOdd.HubLayout

/-! Each physical read is either in the currently written operand
or on a row outside the active instruction and its guards. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

open Network Function

def Touch (A : Block.ArraySpec) (j x y : ℕ) :=
  (x = left j+1 ∧ y = (Block.rows A j).1) ∨
  (x = left j+7 ∧ y = (Block.rows A j).2.1) ∨
  (x = left j+15 ∧ y = (Block.rows A j).2.2)

def direction (i x : ℕ) : Store.Mode :=
  (decide (left i < x ∧ x < left i+24),decide (x ≤ left i))

def mode (m : Keys) (Q : List Event) (k x : ℕ) : Store.Mode :=
  direction (main (Q.getD (m.idxOf k) ([],[],0,false,[]))) x

variable {N i j x y k : ℕ} {m t : Keys} {r : Rows} {v : Values} {A : Block.ArraySpec}
    {P Q R : List Event} {q : Event} {B : Address} {T : Table}

theorem mode_at (B : Address) (T : Table) (he : Q = P ++ q :: R) :
    mode (marks B T Q) Q (marker B (beforeJobs T P q)) = direction (main q) := by
  funext x
  rw [mode,mark_idx _ _ he]
  simp [he,List.getD_eq_getElem?_getD]

theorem Touch.not_avoids (h : Touch A j x y) : ¬Avoids (A j) y := by
  unfold Touch Block.rows at h
  unfold Avoids
  grind

theorem Touch.inside (h : Touch A j x y) : Inside (left j) (left j+24) x ∧ x+5 < left j+24 := by
  unfold Touch at h
  unfold Inside
  omega

theorem Touch.same (h : Touch A j x y) : (direction j x).1 = true :=
  decide_eq_true h.inside.1

theorem Touch.other (h : Touch A j x y) (hne : j ≠ i) :
    direction i x = (false,decide ((address j).2 ≤ (address i).1)) := by
  have hx := h.inside.1
  simp only [left,Inside] at hx
  by_cases hh : j < i
  · simp [direction,address,left,show ¬(2+24*i < x) by omega,show x ≤ 2+24*i by omega,
      show 2+24*j+24 ≤ 2+24*i by omega]
  · simp [direction,address,left,show ¬(x < 2+24*i+24) by omega,show ¬(x ≤ 2+24*i) by omega,
      show ¬(2+24*j+24 ≤ 2+24*i) by omega]

theorem Touch.gap (h : Touch A j x y) (r : Rows) (v : Values) :
    Gap address j x (missing r v x j) := by
  refine ⟨h.inside.1.1,h.inside.2,?_⟩
  intro z hz
  have hb : z ∈ ends (rowData r v j) := by
    have sub {a b : ℕ} (he : z ∈ ends (cut x v a b)) : z ∈ ends (signal a (v a b)) := by
      unfold cut at he
      split at he
      · contradiction
      exact he
    simp only [missing,ends_append,List.mem_append] at hz
    simp only [rowData,ports,ends_append,List.mem_append]
    exact Or.imp_left (Or.imp (Or.imp sub sub) sub) hz
  have hp : (ends (rowData r v j)).Perm (List.range' (left j+1) 24) := ports_ends _ _ _ _
  obtain ⟨_,_,_⟩ := List.mem_range'.mp (hp.mem_iff.mp hb)
  simp only [address]
  omega

theorem touch_of_used (h : ¬Avoids (A j) y) : ∃ x, Touch A j x y := by
  simp only [Touch,Block.rows,Avoids] at *
  by_cases h1 : (Block.ids (A j)).1 = y
  · exact ⟨_,.inl ⟨rfl,h1.symm⟩⟩
  by_cases h2 : (Block.ids (A j)).2.1 = y
  · exact ⟨_,.inr (.inl ⟨rfl,h2.symm⟩)⟩
  exact ⟨_,.inr (.inr ⟨rfl,by grind⟩)⟩

theorem Targets.eq_of_key (h : Targets m t) (hy : y ∈ hiddenIds t)
    (he : key m t y = key m t x) : y = x := by
  by_cases hx : x ∈ hiddenIds t
  · exact h.inj hy hx he
  exact (h.not_zero hy (he.trans (h.absent hx))).elim

theorem Targets.touch (h : Targets m t) (hy : y ∈ hiddenIds t)
    (hx : x ∈ occ N (assign (Block.rows A) (key m t)) (key m t y)) :
    ∃ j < N, Touch A j x y := by
  obtain ⟨j,hj,hh⟩ := occ_mem.mp hx
  refine ⟨j,hj,?_⟩
  rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact .inl ⟨h1,h.eq_of_key hy h2⟩
  · exact .inr (.inl ⟨h1,h.eq_of_key hy h2⟩)
  · exact .inr (.inr ⟨h1,h.eq_of_key hy h2⟩)

theorem missing1 (r : Rows) (v : Values) (j : ℕ) :
    missing r v (left j+1) j =
      Tile.blank1 (left j) (v (left j+7) (r j).2.1) (v (left j+15) (r j).2.2) := by
  simp [missing,cut]
  cases v (left j+7) (r j).2.1 <;> cases v (left j+15) (r j).2.2 <;> rfl

theorem missing2 (r : Rows) (v : Values) (j : ℕ) :
    missing r v (left j+7) j =
      Tile.blank2 (left j) (v (left j+1) (r j).1) (v (left j+15) (r j).2.2) := by
  simp [missing,cut]
  cases v (left j+1) (r j).1 <;> cases v (left j+15) (r j).2.2 <;> rfl

theorem missing3 (r : Rows) (v : Values) (j : ℕ) :
    missing r v (left j+15) j =
      Tile.blank3 (left j) (v (left j+1) (r j).1) (v (left j+7) (r j).2.1) := by
  simp [missing,cut]
  cases v (left j+1) (r j).1 <;> cases v (left j+7) (r j).2.1 <;> rfl

theorem Touch.dormant (h : Touch A j x y) (hs : Safe A q y) (hne : j ≠ main q)
    (r : Rows) (v : Values) :
    Dormant (address j).2 x (middle (Block.table A) q (rev q) j) (missing r v x j) := by
  have hn : j ∉ guards q := fun he => h.not_avoids (hs.guard _ he)
  simp only [middle,update_of_ne hne,holds,overlay,ite_eq_right hn,rest,
    Block.table,Block.base_eq,address]
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · rw [missing1]
    exact Tile.first_at _ _ _ _
  · rw [missing2]
    exact Tile.second_at _ _ _ _
  · rw [missing3]
    exact Tile.third_at _ _ _ _

theorem Touch.special (h : Touch A (main q) x y) (hs : Safe A q y)
    (r : Rows) (v : Values) :
    Special (address (main q)).1 (address (main q)).2 (distinguished (Block.table A) q).1 x
      (middle (Block.table A) q (rev q) (main q)) (missing r v x (main q)) := by
  rcases h with ⟨_,he⟩|⟨_,he⟩|⟨rfl,he⟩
  · exact (hs.active.1 he.symm).elim
  · exact (hs.active.2.1 he.symm).elim
  have hw := hs.active.2.2 he.symm
  simp only [middle,update_self,distinguished,Block.table,Block.run,hw.1,missing3,address]
  exact Tile.special_at _ _ hw.2 _ _ _

theorem Touch.read (h : Touch A j x y) (hs : Safe A q y) (hj : j < N)
    (r : Rows) (v : Values) :
    Read (width N) (domain N) address (middle (Block.table A) q (rev q))
      (main q) (distinguished (Block.table A) q).1 (direction (main q) x) j x
      (rowData r v) (missing r v x j) := by
  refine ⟨row_line _ _ _,hj,h.gap _ _,?_,fun hn => ⟨h.other hn,h.dormant hs hn _ _⟩⟩
  rintro rfl
  exact ⟨h.same,h.special hs _ _⟩

end SmithOdd.Pairing.Schedule.Grid
