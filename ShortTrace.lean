module

public import ShortLocal

@[expose] public section

/-! Actual local prefix observations, indexed by framed command offset. A
trace can be read from any global implementation satisfying the local visit
rule. Its derivation records the active multiset throughout. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Steps

abbrev Observation := ℕ → Prop

def marker : Action → ℕ → Option ℕ
  | .route _ _, _ => none
  | .center _ i _, k => if k = 2 then some i else none

def target : List Action → ℕ → Option ℕ
  | [], _ => none
  | a::P, k => if k < cost a then marker a k else target P (k-cost a)

def row (v : Setting) (H : Bank) (b : Armed) (d : Bool) (k : ℕ) :=
  ok v H ∧ seen v b.1 (stateAt (beforeRow b.2 d) (localWord (.route b d)) (k-2))

def crossing (v : Setting) (c : Center) (k : ℕ) :=
  ready v c.guard ∧ seen v c.main (stateAt (side Fast.routes c.rev)
    (localWord (fire c)) (k-2))

def join (P : List Action) (f g : Observation) (k : ℕ) :=
  if k < length P then f k else g (k - length P)

inductive Trace (v : Setting) : Bank → List Action → Bank → List Center → Observation → Prop
  | nil (H : Bank) : Trace v H [] H [] (fun _ => ok v H)
  | append {H J K : Bank} {P Q : List Action} {L R : List Center} {f g : Observation} :
      Trace v H P J L f → Trace v J Q K R g → Trace v H (P++Q) K (L++R) (join P f g)
  | install {H : Bank} {b : Armed} : Safe v H b →
      Trace v H [enter b] (H+{b}) [] (row v H b true)
  | remove {H : Bank} {b : Armed} : Safe v H b →
      Trace v (H+{b}) [leave b] H [] (row v H b false)
  | center (c : Center) : Trace v (start c) [fire c] (stop c) [c] (crossing v c)

variable {v : Setting} {H J K : Bank} {b : Armed} {P Q : List Action}
  {L R : List Center} {f g : Observation}

theorem Runs.observe (h : Runs v H P J L) : ∃ f, Trace v H P J L f := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨_,a⟩ := ih₁
    obtain ⟨_,b⟩ := ih₂
    exact ⟨_,a.append b⟩
  | install h => exact ⟨_,.install h⟩
  | remove h => exact ⟨_,.remove h⟩
  | center c => exact ⟨_,.center c⟩

theorem Safe.row_iff (h : Safe v H b) (d : Bool) (k : ℕ) : row v H b d k ↔ ok v H :=
  (h.physical d).2.2 _

theorem Safe.ok_iff (h : Safe v H b) : ok v (H+{b}) ↔ ok v H := by
  rw [ok_add,ok_one]
  exact and_iff_left_of_imp h.endpoint

theorem crossing_iff (v : Setting) (c : Center) (k : ℕ) :
    crossing v c k ↔ if k ≤ 2 then Steps.old v c else Steps.new v c :=
  (center_physical v c).2.2 k

theorem Trace.bounds (h : Trace v H P J L f) :
    (f 0 ↔ ok v H) ∧ ∀ k, length P ≤ k → (f k ↔ ok v J) := by
  induction h with
  | nil => exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  | @append H J K P Q L R f g _ _ ih₁ ih₂ =>
    constructor
    · unfold join
      split
      · exact ih₁.1
      · rw [Nat.zero_sub,ih₂.1,←ih₁.2 0 (by omega)]
        exact ih₁.1
    · intro k hk
      rw [length_app] at hk
      rw [join,ite_eq_right (by omega)]
      exact ih₂.2 _ (by omega)
  | install h => exact ⟨h.row_iff _ _,fun _ _ => (h.row_iff _ _).trans h.ok_iff.symm⟩
  | remove h => exact ⟨(h.row_iff _ _).trans h.ok_iff.symm,fun _ _ => h.row_iff _ _⟩
  | center c =>
    constructor
    · rw [crossing_iff,ite_eq_left (by decide),start,ok_add,ok_one,ok_list]
      rfl
    · intro k hk
      change 5 ≤ k at hk
      rw [crossing_iff,ite_eq_right (by omega),stop,ok_add,ok_one,ok_list]
      rfl

theorem target_append (P Q : List Action) (k : ℕ) :
    target (P++Q) k = if k < length P then target P k else target Q (k-length P) := by
  induction P generalizing k with
  | nil => simp [length]
  | cons a P ih =>
    simp only [List.cons_append,length_cons,target]
    by_cases hk : k < cost a
    · rw [ite_eq_left hk,ite_eq_left (by omega),ite_eq_left hk]
    · rw [ite_eq_right hk,ite_eq_right hk,ih]
      split_ifs <;> first | rfl | omega | congr 1; omega

def changed (f : Observation) (k : ℕ) := ¬ (f k ↔ f (k+1))

theorem Trace.join_change (h : Trace v H P J L f) (j : Trace v J Q K R g) (k : ℕ) :
    changed (join P f g) k ↔
      if k < length P then changed f k else changed g (k-length P) := by
  unfold changed join
  by_cases hk : k < length P
  · rw [ite_eq_left hk,ite_eq_left hk]
    split
    · rfl
    · rw [show k+1-length P = 0 by omega,j.bounds.1,h.bounds.2 (k+1) (by omega)]
  · rw [ite_eq_right hk,ite_eq_right hk,ite_eq_right (by omega),show k+1-length P = k-length P+1 by omega]

theorem target_bound (P : List Action) (k : ℕ) (h : k ≥ length P) : target P k = none := by
  induction P generalizing k with
  | nil => rfl
  | cons a P ih =>
    rw [length_cons] at h
    rw [target,ite_eq_right (by omega)]
    exact ih _ (by omega)

theorem crossing_changed (v : Setting) (c : Center) (k : ℕ) :
    changed (crossing v c) k ↔ k = 2 ∧ passes v c := by
  rw [changed,crossing_iff,crossing_iff,xor_rule]
  rcases lt_trichotomy k 2 with hk|rfl|hk
  · simp [hk.le,hk.ne,show k+1 ≤ 2 by omega]
  · simp
  · simp [hk.ne',show ¬k ≤ 2 by omega,show ¬k+1 ≤ 2 by omega]

/-- Exact classification at each framed command. No uniqueness assumption on
the list of centers is needed here. -/
theorem Trace.classify (h : Trace v H P J L f) (k : ℕ) :
    match target P k with
    | none => ¬changed f k
    | some i => ∃ c ∈ L, c.target = i ∧ (changed f k ↔ passes v c) := by
  induction h generalizing k with
  | nil => exact fun h => h Iff.rfl
  | @append H J K P Q L R f g h j ih₁ ih₂ =>
    rw [target_append]
    have hc := h.join_change j k
    by_cases hk : k < length P
    · rw [ite_eq_left hk] at hc ⊢
      have a := ih₁ k
      cases ht : target P k <;> rw [ht] at a
      · exact mt hc.mp a
      · obtain ⟨c,hc₀,he,hw⟩ := a
        exact ⟨c,List.mem_append_left _ hc₀,he,hc.trans hw⟩
    · rw [ite_eq_right hk] at hc ⊢
      have a := ih₂ (k-length P)
      cases ht : target Q (k-length P) <;> rw [ht] at a
      · exact mt hc.mp a
      · obtain ⟨c,hc₀,he,hw⟩ := a
        exact ⟨c,List.mem_append_right _ hc₀,he,hc.trans hw⟩
  | @install H b h =>
    by_cases hk : k < cost (enter b)
    · rw [target,ite_eq_left hk]
      exact fun hn => hn ((h.row_iff _ k).trans (h.row_iff _ (k+1)).symm)
    · rw [target,ite_eq_right hk]
      exact fun hn => hn ((h.row_iff _ k).trans (h.row_iff _ (k+1)).symm)
  | @remove H b h =>
    by_cases hk : k < cost (leave b)
    · rw [target,ite_eq_left hk]
      exact fun hn => hn ((h.row_iff _ k).trans (h.row_iff _ (k+1)).symm)
    · rw [target,ite_eq_right hk]
      exact fun hn => hn ((h.row_iff _ k).trans (h.row_iff _ (k+1)).symm)
  | center c =>
    change (match (if k < 5 then (if k = 2 then some c.target else none) else none) with
      | none => ¬changed (crossing v c) k
      | some i => ∃ e ∈ [c], e.target = i ∧ (changed (crossing v c) k ↔ passes v e))
    by_cases hk : k = 2
    · subst k
      simp [crossing_changed]
    · simp [hk,crossing_changed]

theorem Trace.spot (h : Trace v H P J L f) {c : Center} (hc : c ∈ L) :
    ∃ k < length P, target P k = some c.target ∧ (changed f k ↔ passes v c) := by
  induction h with
  | @append H J K P Q L R f g h j ih₁ ih₂ =>
    rcases List.mem_append.mp hc with hl|hr
    · obtain ⟨k,hk,he,hw⟩ := ih₁ hl
      refine ⟨k,by rw [length_app]; omega,?_,?_⟩
      · rw [target_append,ite_eq_left hk,he]
      · rw [h.join_change j,ite_eq_left hk,hw]
    · obtain ⟨k,hk,he,hw⟩ := ih₂ hr
      refine ⟨length P + k,by rw [length_app]; omega,?_,?_⟩
      · rw [target_append,ite_eq_right (by omega),Nat.add_sub_cancel_left,he]
      · rw [h.join_change j,ite_eq_right (by omega),Nat.add_sub_cancel_left,hw]
  | center d =>
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨2,by change 2 < 5; decide,rfl,by simp [crossing_changed]⟩
  | _ => cases hc

end SmithOdd.Short.Visits
