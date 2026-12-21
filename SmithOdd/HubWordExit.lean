module
public import SmithOdd.HubWord

/-! Interpret the finite matching word theorem with ordinary natural
labels. Neither the external contact colors nor the ring colors are
constrained beyond their declared intervals. -/
@[expose] public section

namespace SmithOdd.Pairing

open Network Tape Function

variable {n : ℕ} {W A E cmds : Wiring} {first last : Wire}

theorem final_matches (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true) :
    Matches n (finalState W first cmds last) := by
  have hm := (trace_spec hw hl).1 (first :: (cmds ++ [last])).length
  rw [stateAt,List.take_length,List.foldl_cons,List.foldl_append] at hm
  exact hm

theorem displayed_matches (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true) (k : ℕ) :
    Matches n (displayed W first cmds last k) := by
  unfold displayed atRow
  split
  · exact hw
  · split
    · exact middle_matches hw hl _
    · exact final_matches hw hl

/-- One ring surrounded by an arbitrary exterior matching on the same
terminal set. The ring flags name the displayed row or the third pairing. -/
def Test (n : ℕ) (W : Wiring) (first : Wire) (cmds E : Wiring) (r : Ring.HasWire) :=
  ∀ f g : Color ℕ, Respects E f →
    Closed 0 (partner 0 W) (target cmds) (stateAt (step W first) cmds) cmds.length f g →
    Ring.Uniform (ringSize cmds) id r g →
      (∀ i < n, f i = f 0) ∧ ∀ i < ringSize cmds, g i = f 0

section
variable [NeZero n] {F : Color (Fin n)} {f g : Color ℕ}

theorem respects_pin (h : Matches n A) (hf : ∀ i < n, F (pin n i) = f i) :
    Respects (pins n A) F ↔ Respects A f := by
  rw [pins,rename_respects]
  exact respects_congr (fun i hi => hf i (h.mem.mp hi))

theorem joined_iff_passes (ha : Matches n A) (he : Matches n E) :
    Joined (pins n A ++ pins n E) ↔ Passes n A E := by
  refine ⟨?_,Passes.joined⟩
  intro h f hf he' i hi
  let F : Color (Fin n) := fun k => f k.val
  have hu (j : ℕ) (hj : j < n) : F (pin n j) = f j := by simp [F,pin_val hj]
  have hr : Respects (pins n A ++ pins n E) F := by
    rw [respects_append,respects_pin ha hu,respects_pin he hu]
    exact ⟨hf,he'⟩
  rw [← hu _ hi,← hu _ (NeZero.pos _)]
  exact h _ hr _ _

private theorem update_pin {u : ℕ} (hu : u < n) (hf : ∀ i < n, F (pin n i) = f i) (c : Bool) :
    ∀ i < n, update F (pin n u) c (pin n i) = update f u c i := by
  intro i hi
  by_cases h : i = u
  · simp [h]
  · have hn : pin n i ≠ pin n u := by
      intro hh
      apply h
      simpa [pin_val hi,pin_val hu] using congrArg Fin.val hh
    rw [update_of_ne hn,update_of_ne h,hf i hi]

private theorem fixed_pin {a : ℕ → ℕ} {M : ℕ → Wiring} {m : ℕ}
    (hm : Matches n (M 0)) (ha : ∀ i < m, a i < n)
    (hf : ∀ i < n, F (pin n i) = f i) :
    Fixed (pin n 0) (pin n ∘ a) (fun i => pins n (M i)) m F g ↔ Fixed 0 a M m f g := by
  induction m generalizing f F with
  | zero =>
    exact respects_pin hm (update_pin (NeZero.pos _) hf (g 0))
  | succ m ih =>
    rw [Fixed, Fixed, comp_apply,hf _ (ha m (by omega))]
    apply and_congr_right
    intro _
    exact ih (fun i hi => ha _ (by omega)) (update_pin (ha _ (by omega)) hf _)

theorem closed_pin (hw : Matches n W) (hl : legalWord W (first :: (cmds ++ [last])) = true)
    (hx : last.1 = partner 0 W) (hf : ∀ i < n, F (pin n i) = f i) :
    Closed (pin n 0) (pin n (partner 0 W)) (pin n ∘ target cmds)
      (stages n W first cmds) cmds.length F g ↔
    Closed 0 (partner 0 W) (target cmds) (stateAt (step W first) cmds) cmds.length f g := by
  have h := program hw hl hx
  have hm := middle_matches hw hl
  have hp := target_bound hw h.first
  unfold Closed
  rw [hf _ (NeZero.pos _),hf _ hp]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact fixed_pin (hm 0) (fun i hi => target_bound (hm _) (h.middle _ hi))
    (update_pin hp hf _)

theorem pass_iff_test (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true)
    (hx : last.1 = partner 0 W) (he : Matches n E) (r : Ring.HasWire) :
    Ring.Pass (ringSize cmds) (atLeg cmds.length) (compiled n W first cmds E) r ↔
      Test n W first cmds E r := by
  have ha : ∀ i < cmds.length, pin n 0 ≠ (pin n ∘ target cmds) i :=
    fun i hi => ((finite_program hw hl hx).1.middle _ hi).ne
  simp only [Ring.Pass,compiled,exterior,respects_append,emit_iff,rename_respects]
  constructor
  · intro h f g he' hc hr
    let F : Color (Fin n) := fun k => f k.val
    let c := coloring cmds.length F g
    have hf (i : ℕ) (hi : i < n) : F (pin n i) = f i := by simp [F,pin_val hi]
    have hg : ∀ i < ringSize cmds, (c ∘ atLeg cmds.length) i = g i := coloring_leg F g
    have hleg : Ring.Uniform (ringSize cmds) (atLeg cmds.length) r c := by
      intro i j hij hj hw
      exact (hg i (by omega)).trans ((hr i j hij hj hw).trans (hg _ hj).symm)
    have hk := h c ⟨(closed_congr ha hg).mpr ((closed_pin hw hl hx hf).mpr hc),
      (respects_pin he hf).mpr he'⟩ hleg
    constructor
    · intro i hi
      rw [← hf _ hi,← hf _ (NeZero.pos _)]
      exact hk (.inl _) (.inl _)
    · intro i hi
      rw [← hf _ (NeZero.pos _),← hg _ hi]
      exact hk _ (.inl _)
  · rintro h c ⟨hc,he'⟩ hr
    let F : Color (Fin n) := c ∘ Sum.inl
    let f := F ∘ pin n
    have hf : ∀ i < n, F (pin n i) = f i := fun _ _ => rfl
    obtain ⟨ht,hg⟩ := h f (c ∘ atLeg cmds.length) ((respects_pin he hf).mp he')
      ((closed_pin hw hl hx hf).mp hc) hr
    have hall (z : Site (Fin n) cmds.length) : c z = f 0 := by
      rcases z with i|⟨i,hi⟩
      · have hh : pin n i.val = i := Fin.ext (pin_val i.isLt)
        change F i = _
        rw [← hh]
        exact ht _ i.isLt
      · simpa [atLeg,Nat.mod_eq_of_lt hi] using hg i hi
    exact fun i j => (hall i).trans (hall j).symm

end

theorem test_exit (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true)
    (hx : last.1 = partner 0 W) (he : Matches n E) {k : ℕ} (hk : k ≤ cmds.length+2) :
    Test n W first cmds E (Ring.exitRow (ringSize cmds) (2*k+1)) ↔
      ¬ (Passes n (displayed W first cmds last k) E ↔
         Passes n (displayed W first cmds last (k+1)) E) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (target_bound hw (program hw hl hx).first))⟩
  have hl' : 2*k+1 < ringSize cmds := by unfold ringSize; omega
  rw [← pass_iff_test hw hl hx he,
    ← Ring.physical_pass (by unfold ringSize; omega) (by unfold ringSize; omega) (by omega) hl',
    ringSize,finite_exit hw hl hx he hk,joined_iff_passes (displayed_matches hw hl _) he,
    joined_iff_passes (displayed_matches hw hl _) he]

theorem test_row (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true)
    (hx : last.1 = partner 0 W) (he : Matches n E) {k : ℕ} (hk : k ≤ cmds.length+3) :
    Test n W first cmds E (Ring.row (ringSize cmds) (2*k)) ↔
      Passes n (displayed W first cmds last k) E := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (target_bound hw (program hw hl hx).first))⟩
  have w := (finite_program hw hl hx).1
  rw [← pass_iff_test hw hl hx he,← joined_iff_passes (displayed_matches hw hl _) he,
    compiled,ringSize,w.pass_iff hk]
  unfold displayed atRow stages
  split_ifs <;> rfl

end SmithOdd.Pairing
