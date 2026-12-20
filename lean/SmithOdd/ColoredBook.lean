import SmithOdd.ColoredCube

/-! Instantiate the unary clock with the predicates already used to
prove SMITH hardness. Only the selector slot needs a special difference
lemma. The two predicates of every other private slot are the old and
new conditions of a single legal command. -/
namespace SmithOdd.ColoredBook
open Undirected Undirected.Book Pairing Pairing.Block Pairing.Net Pairing.Script
open Pairing.Schedule (Setting)
open ColoredCube (Point Event)

variable (M : Books) (z : Known)

def width := spanL M z + spanR M z

theorem width_ge : 3 ≤ width M z :=
  Nat.add_le_add (left_big M z) (right_big M z)

/-- The constant wire 0 and unused wires are all false. -/
def setting {b : ℕ} (d : Fin b → Bool) (i : ℕ) : Bool :=
  if h : i-1 < b then if i = 0 then false else d ⟨i-1,h⟩ else false

@[simp] theorem setting_zero {b : ℕ} (d : Fin b → Bool) : setting d 0 = false := by
  simp [setting]

@[simp] theorem setting_at {b : ℕ} (d : Fin b → Bool) (i : Fin b) :
    setting d (i.val+1) = d i := by
  simp [setting]

def P (j : ℕ) (d : Fin (width M z) → Bool) : Prop :=
  Start (setting d) ((program M z).drop j)

/-- The targets are precisely the data wire numbers and a single 0
(the mark). This includes uniqueness of the public occurrence. -/
theorem perm_targets :
    (targets (program M z)).Perm (0 :: window 0 (width M z)) := by
  have ht : (targets (program M z)).Perm (0 :: vars (program M z)) := by
    rw [targets_program,program_vars,← totalR]
    exact List.perm_middle (l₁ := [x M z,y M z]) (l₂ := names (copyR M z) ++
      (window 0 (spanL M z)).reverse) (a := 0)
  refine ht.trans (List.Perm.cons _ ?_)
  rw [program_vars,width,Record.window_add,Nat.zero_add]
  exact List.perm_append_comm.trans ((List.reverse_perm _).append_right _)

theorem program_length : (program M z).length = width M z + 1 := by
  simpa [targets] using (perm_targets M z).length_eq

theorem targets_length : (targets (program M z)).length = width M z + 1 := by
  simpa using (perm_targets M z).length_eq

theorem distinct : (targets (program M z)).Nodup := by
  apply (perm_targets M z).symm.nodup
  exact List.nodup_cons.mpr ⟨by simp [window_mem],List.nodup_range'⟩

theorem all_targets (i : ℕ) : i ∈ targets (program M z) ↔ i ≤ width M z := by
  rw [(perm_targets M z).mem_iff,List.mem_cons,window_mem]
  omega

def slot (j : Fin (width M z+1)) : Step :=
  (program M z)[j.val]'(by rw [program_length]; exact j.isLt)

theorem at_slot (j : Fin (width M z+1)) :
    (targets (program M z))[j.val]'(by rw [targets_length]; exact j.isLt) =
      bit (slot M z j) := List.getElem_map _

theorem slot_mem (j : Fin (width M z+1)) : slot M z j ∈ program M z :=
  List.getElem_mem _

def slots : Fin (width M z+1) ≃ Fin (width M z+1) where
  toFun j := ⟨bit (slot M z j),Nat.lt_succ_of_le ((all_targets M z _).mp
    (List.mem_map_of_mem (slot_mem M z j)))⟩
  invFun i := ⟨(targets (program M z)).idxOf i.val,by
    refine lt_of_lt_of_eq ?_ (targets_length M z)
    exact List.idxOf_lt_length_iff.mpr ((all_targets M z _).mpr (Nat.le_of_lt_succ i.isLt))⟩
  left_inv j := by
    apply Fin.ext
    change (targets (program M z)).idxOf (bit (slot M z j)) = j.val
    rw [← at_slot M z j]
    exact (distinct M z).idxOf_getElem _ _
  right_inv i := by
    apply Fin.ext
    let j : Fin (width M z+1) := ⟨(targets (program M z)).idxOf i.val,
      lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr
        ((all_targets M z _).mpr (Nat.le_of_lt_succ i.isLt))) (targets_length M z)⟩
    change bit (slot M z j) = i.val
    rw [← at_slot M z j]
    exact List.getElem_idxOf _

def target := (slots M z).trans (finSuccEquiv (width M z))

theorem target_some {j : Fin (width M z+1)} {i : Fin (width M z)} :
    target M z j = some i ↔ bit (slot M z j) = i.val+1 := by
  rw [target,Equiv.trans_apply,← Equiv.eq_symm_apply,Fin.ext_iff]
  rfl

theorem target_none {j : Fin (width M z+1)} :
    target M z j = none ↔ bit (slot M z j) = 0 := by
  rw [target,Equiv.trans_apply,← Equiv.eq_symm_apply,Fin.ext_iff]
  rfl


variable {v v' : Setting} {i : ℕ}

def agree (i : ℕ) (v v' : Setting) := ∀ k, k ≠ i → v k = v' k

theorem eval_agree (h : agree i v v') {c : Spec}
    (hc : Pairing.Schedule.Grid.Avoids c i) (side : Bool) :
    eval c v side = eval c v' side := by
  simp only [eval,Block.read,h c.2.1.1 hc.1,h c.2.2.1.1 hc.2.1,h c.2.2.2.1 hc.2.2]

theorem pass_agree (h : agree i v v') {g : List Spec}
    (hg : ∀ c ∈ g, Pairing.Schedule.Grid.Avoids c i) :
    Pass v g ↔ Pass v' g :=
  forall_congr' fun c => forall_congr' fun hc => by rw [eval_agree h (hg c hc)]

theorem write_disagrees (a b d e : Bool) :
    (¬ ((d == (e && a && b)) = true ↔ (d == (!e && a && b)) = true)) ↔
      (a && b) = true := by
  cases a <;> cases b <;> cases d <;> cases e <;> decide

theorem eval_independent (h : agree i v v') {c : Spec}
    (hc : Pairing.Schedule.Grid.Writable c i) (s : Bool) :
    (¬ (eval c v s = true ↔ eval c v (!s) = true)) ↔
    (¬ (eval c v' s = true ↔ eval c v' (!s) = true)) := by
  by_cases he : (ids c).2.2 = i
  · have hw := (hc.2.2 he).1
    simp only [eval,hw,Block.write,ite_true,Bool.false_eq_true,ite_false,write_disagrees]
    simp only [Block.read,h c.2.1.1 hc.1,h c.2.2.1.1 hc.2.1]
  have ha : Pairing.Schedule.Grid.Avoids c i := ⟨hc.1,hc.2.1,he⟩
  rw [eval_agree h ha,eval_agree h ha]

theorem guarded_change (p q r : Prop) :
    (¬ (p ∧ q ↔ p ∧ r)) ↔ p ∧ ¬ (q ↔ r) := by tauto

theorem ordinary_independent (j : Fin (width M z+1)) (hi : bit (slot M z j) ≠ 0)
    (h : agree (bit (slot M z j)) v v') :
    Difference v (slot M z j) ↔ Difference v' (slot M z j) := by
  obtain ⟨hw,hg⟩ := (program_legal M z _ (slot_mem M z j)).2.2 hi
  simp only [Difference,Before,After,At,guarded_change]
  exact and_congr (pass_agree h hg) (eval_independent h hw _)

theorem selector_logic (a t u w : Bool) :
    (¬ (SelectorBlock.old a w = true ↔
      ((a || !u) && SelectorBlock.new a t u w) = true)) ↔ (t && !u) = true := by
  cases a <;> cases t <;> cases u <;> cases w <;> decide

theorem selector_independent (hv : v 0 = false) (hv' : v' 0 = false)
    (h : agree (y M z) v v') :
    (¬ (Before v (pivot M z) ↔ Before v (publicStep M z))) ↔
    (¬ (Before v' (pivot M z) ↔ Before v' (publicStep M z))) := by
  have hy : y M z ≠ 0 := Nat.succ_ne_zero _
  have hg := (pivot_legal M z).2.2 hy
  have hs : Pass v (source M z) ↔ Pass v' (source M z) :=
    pass_agree h fun c hc => hg.2 c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  simp only [selector_before,selector_after M z hv,selector_after M z hv',guarded_change,
    selector_logic,hs,h (T M z) (by unfold T y spanL; omega),h (x M z) (by unfold x y; omega)]


theorem slot_drop (j : Fin (width M z+1)) :
    (program M z).drop j.val = slot M z j :: (program M z).drop (j.val+1) :=
  List.drop_eq_getElem_cons (by rw [program_length]; exact j.isLt)

theorem joins_at (j : Fin (width M z+1)) (hj : j.val ≠ 1) (hv : v 0 = false) :
    After v (slot M z j) ↔ Start v ((program M z).drop (j.val+1)) := by
  have h : program M z = (program M z).take j.val ++
      slot M z j :: (program M z).drop (j.val+1) := by
    rw [← slot_drop,List.take_append_drop]
  have hl : ((program M z).take j.val).length = j.val := by
    rw [List.length_take,program_length,min_eq_left (le_of_lt j.isLt)]
  generalize (program M z).take j.val = L at h hl
  cases L with
  | nil =>
    have he := List.cons.inj h
    rw [← he.1,← he.2]
    exact (enter M z v).2
  | cons a L =>
    cases L with
    | nil => exact (hj (by simpa using hl.symm)).elim
    | cons b R =>
      exact (rest_walk M z hv).joins R _ _ (List.cons.inj (List.cons.inj h).2).2

theorem step_change (j : Fin (width M z+1)) (hj : j.val ≠ 1)
    (d : Fin (width M z) → Bool) :
    (¬ (P M z j.val d ↔ P M z (j.val+1) d)) ↔ Difference (setting d) (slot M z j) := by
  rw [P,P,slot_drop,← joins_at M z j hj (setting_zero d)]
  rfl

theorem setting_agree {b : ℕ} {d d' : Fin b → Bool} {j : Fin b}
    (h : ∀ k, k ≠ j → d k = d' k) :
    agree (j.val+1) (setting d) (setting d') := by
  intro k hk
  unfold setting
  split_ifs with hk' hk0
  · rfl
  · exact h _ (fun he => hk (by have := congrArg Fin.val he; simp at this; omega))
  rfl

theorem private_independent (j : Fin (width M z+1)) (i : Fin (width M z))
    (hi : target M z j = some i) (d d' : Fin (width M z) → Bool)
    (h : ∀ k, k ≠ i → d k = d' k) :
    (¬ (P M z j.val d ↔ P M z (j.val+1) d)) ↔
    (¬ (P M z j.val d' ↔ P M z (j.val+1) d')) := by
  have hb := (target_some M z).mp hi
  have ha : agree (bit (slot M z j)) (setting d) (setting d') := hb.symm ▸ setting_agree h
  by_cases hj : j.val = 1
  · have hs : slot M z j = pivot M z := by
      have hq := slot_drop M z j
      rw [hj] at hq
      exact (List.cons.inj hq).1.symm
    rw [hj]
    rw [hs] at ha
    exact selector_independent M z (setting_zero d) (setting_zero d') ha
  rw [step_change M z j hj,step_change M z j hj]
  exact ordinary_independent M z j (by omega) ha

/-- No postulate about a valid transition schedule is needed. -/
def schedule : ColoredCube.Schedule (width M z) where
  P := P M z
  target := target M z
  beginFalse d := (enter M z (setting d)).1
  endFalse d := by
    rw [P,List.drop_eq_nil_of_le (program_length M z).le]
    exact id
  private_independent := private_independent M z

end SmithOdd.ColoredBook
