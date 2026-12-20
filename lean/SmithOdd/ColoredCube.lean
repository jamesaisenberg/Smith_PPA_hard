import SmithOdd.LeafPlan

/-! A unary clock for the colored cube of Hajiaghayi, Lemma 4.1.
Coordinates are the tag, b clock bits and b data bits. A clock layer
is an instruction, indexed from zero. Its two clock edges are tested
by the predicates on the boundaries of the instruction. -/
namespace SmithOdd.ColoredCube

abbrev Coord (b : ℕ) := Option (Fin b ⊕ Fin b)
abbrev Point (b : ℕ) := Coord b → Bool
abbrev Event (b : ℕ) := Option (Coord b)

structure Schedule (b : ℕ) where
  P : ℕ → (Fin b → Bool) → Prop
  target : Fin (b+1) ≃ Option (Fin b)
  beginFalse : ∀ d, ¬ P 0 d
  endFalse : ∀ d, ¬ P (b+1) d
  private_independent : ∀ (j : Fin (b+1)) (i : Fin b), target j = some i →
    ∀ d v : Fin b → Bool, (∀ k, k ≠ i → d k = v k) →
      ((¬ (P j.val d ↔ P (j.val+1) d)) ↔ (¬ (P j.val v ↔ P (j.val+1) v)))

variable {b : ℕ}

def clock (w : Point b) (k : Fin b) := w (some (.inl k))
def data (w : Point b) (k : Fin b) := w (some (.inr k))
def code (b j : ℕ) (k : Fin b) : Bool := decide (k.val < j)

def vertex (j : ℕ) (d : Fin b → Bool) : Point b
  | none => true
  | some (.inl i) => code b j i
  | some (.inr i) => d i

def cross : Option (Fin b) → Event b
  | none => none
  | some i => some (some (.inr i))

def side (S : Schedule b) (u : Option (Fin b)) (w : Point b) : Prop :=
  let j := S.target.symm u
  clock w = code b j.val ∧ ¬ (S.P j.val (data w) ↔ S.P (j.val+1) (data w))

def occurs (S : Schedule b) (e : Event b) (w : Point b) : Prop :=
  w none = true ∧ match e with
    | none => side S none w
    | some none => False
    | some (some (.inl i)) => S.P (i.val+1) (data w) ∧
        ∀ k : Fin b, k ≠ i → clock w k = decide (k.val < i.val)
    | some (some (.inr i)) => side S (some i) w

def color : Event b → Fin 3
  | some (some (.inl i)) => ⟨i.val % 2, by omega⟩
  | _ => 2

theorem origin (S : Schedule b) (e : Event b) : ¬ occurs S e (fun _ => false) :=
  fun h => Bool.false_ne_true h.1

theorem independent (S : Schedule b) (i : Coord b) {w v : Point b}
    (h : ∀ j, j ≠ i → w j = v j) :
    occurs S (some i) w ↔ occurs S (some i) v := by
  rcases i with _|⟨i|i⟩
  · simp [occurs]
  · have ht := h none (by simp)
    have hd : data w = data v := funext fun k => h _ (by simp)
    have hc (k : Fin b) (hk : k ≠ i) : clock w k = clock v k := h _ (by simp [hk])
    simp only [occurs,ht,hd]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun k => forall_congr' fun hk => by rw [hc k hk]
  · have ht := h none (by simp)
    have hc : clock w = clock v := funext fun k => h _ (by simp)
    have hd (k : Fin b) (hk : k ≠ i) : data w k = data v k := h _ (by simp [hk])
    simp only [occurs,ht,side,hc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      S.private_independent _ i (S.target.apply_symm_apply _) _ _ hd


theorem code_inj {j k : ℕ} (hj : j ≤ b) (hk : k ≤ b) :
    code b j = code b k ↔ j = k := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  by_cases h1 : j < k
  · have he := congrFun h ⟨j,by omega⟩
    simp [code,h1] at he
  by_cases h2 : k < j
  · have he := congrFun h ⟨k,by omega⟩
    simp [code,h2] at he
  omega

theorem clock_iff (w : Point b) (i : Fin b) :
    (∀ k : Fin b, k ≠ i → clock w k = decide (k.val < i.val)) ↔
      clock w = code b i.val ∨ clock w = code b (i.val+1) := by
  constructor
  · intro hc
    cases hi : clock w i
    · left; funext k
      by_cases he : k = i
      · subst k; simp [hi,code]
      exact hc _ he
    right; funext k
    by_cases he : k = i
    · subst k; simp [hi,code]
    have : k.val ≠ i.val := fun h => he (Fin.ext h)
    rw [hc _ he,code,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; omega
  rintro (ha|ha) k hk
  · rw [ha]; rfl
  have : k.val ≠ i.val := fun h => hk (Fin.ext h)
  rw [ha,code,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; omega

theorem has_layer (S : Schedule b) {e : Event b} {w : Point b} (h : occurs S e w) :
    ∃ j : Fin (b+1), clock w = code b j.val := by
  obtain ⟨_,h⟩ := h
  rcases e with _|(_|⟨i|i⟩)
  · exact ⟨S.target.symm none,h.1⟩
  · contradiction
  · rcases (clock_iff w i).mp h.2 with ha|ha
    · exact ⟨i.castSucc,ha⟩
    exact ⟨i.succ,ha⟩
  exact ⟨S.target.symm (some i),h.1⟩

def tick (b k : ℕ) : Event b :=
  if h : k < b then some (some (.inl ⟨k,h⟩)) else some none

theorem tick_color {i : ℕ} (h : i < b) : (color (tick b i)).val = i % 2 := by
  simp [tick,h,color]

theorem cross_color (u : Option (Fin b)) : (color (cross u)).val = 2 := by
  cases u <;> rfl

theorem tick_ne_cross (b k : ℕ) (u : Option (Fin b)) : tick b k ≠ cross u := by
  cases u <;> simp [tick,cross] <;> split <;> simp

theorem is_tick (i : Fin b) (k : ℕ) :
    some (some (.inl i)) = tick b k ↔ i.val = k := by
  unfold tick
  split
  · simp [Fin.ext_iff]
  simp; omega

theorem is_cross (S : Schedule b) (j : Fin (b+1)) (u : Option (Fin b)) :
    cross u = cross (S.target j) ↔ j.val = (S.target.symm u).val := by
  have hi : Function.Injective (@cross b) := by
    rintro (_|a) (_|a') he <;> simp_all [cross]
  rw [hi.eq_iff,← Fin.ext_iff,Equiv.eq_symm_apply,eq_comm]

theorem side_iff (S : Schedule b) (j : Fin (b+1)) (w : Point b)
    (hc : clock w = code b j.val) (u : Option (Fin b)) :
    side S u w ↔ cross u = cross (S.target j) ∧
      ¬ (S.P j.val (data w) ↔ S.P (j.val+1) (data w)) := by
  simp only [side,hc,is_cross,code_inj (Nat.le_of_lt_succ j.isLt)
    (Nat.le_of_lt_succ (S.target.symm u).isLt)]
  exact and_congr_right fun h => by rw [h]

/-- At a genuine layer the only possible events are the earlier clock edge,
the later clock edge, and the data edge (or the unique public mark). -/
theorem occurs_at (S : Schedule b) (j : Fin (b+1)) (w : Point b)
    (ht : w none = true) (hc : clock w = code b j.val) (e : Event b) :
    occurs S e w ↔
      (e = tick b (j.val-1) ∧ S.P j.val (data w)) ∨
      (e = tick b j.val ∧ S.P (j.val+1) (data w)) ∨
      (e = cross (S.target j) ∧ ¬ (S.P j.val (data w) ↔ S.P (j.val+1) (data w))) := by
  have cross_iff (u : Option (Fin b)) :
      occurs S (cross u) w ↔
       cross u = cross (S.target j) ∧ ¬ (S.P j.val (data w) ↔ S.P (j.val+1) (data w)) := by
    rw [← side_iff S j w hc u]
    cases u <;> simp [cross,occurs,ht]
  have hj := Nat.le_of_lt_succ j.isLt
  have h0 (h : S.P j.val (data w)) : 0 < j.val :=
    Nat.pos_of_ne_zero fun hz => S.beginFalse _ (hz ▸ h)
  have h1 (h : S.P (j.val+1) (data w)) : j.val < b := by
    by_contra he
    have h' : j.val = b := by omega
    exact S.endFalse _ (h' ▸ h)
  rcases e with _|(_|⟨i|i⟩)
  · rw [show (none : Event b) = cross none from rfl,cross_iff]
    simp only [(tick_ne_cross b _ none).symm,false_and,false_or]
  · have he (u : Option (Fin b)) : (some none : Event b) ≠ cross u := by cases u <;> simp [cross]
    simp only [occurs,ht,true_and,he,false_and,or_false]
    refine iff_of_false id ?_
    rintro (⟨ha,hp⟩|⟨ha,hp⟩)
    · have := h0 hp
      simp [tick,show j.val-1 < b by omega] at ha
    simp [tick,h1 hp] at ha
  · have he (u : Option (Fin b)) : some (some (.inl i)) ≠ cross u := by cases u <;> simp [cross]
    simp only [occurs,ht,true_and,clock_iff]
    simp only [hc,code_inj hj i.isLt.le,
      code_inj hj (Nat.succ_le_of_lt i.isLt),is_tick,he,false_and,or_false]
    constructor
    · rintro ⟨hp,ha|ha⟩
      · right; rw [ha]; exact ⟨rfl,hp⟩
      left; rw [ha]; exact ⟨rfl,hp⟩
    rintro (⟨ha,hp⟩|⟨ha,hp⟩)
    · have := h0 hp
      rw [show i.val+1 = j.val by omega]; exact ⟨hp,.inr (by omega)⟩
    rw [ha]; exact ⟨hp,.inl rfl⟩
  rw [show some (some (.inr i)) = cross (some i) from rfl,cross_iff]
  simp only [(tick_ne_cross b _ (some i)).symm,false_and,false_or]


theorem zero_or_two (S : Schedule b) (w : Point b) :
    (∀ e, ¬ occurs S e w) ∨
    (∃ e₁ e₂, e₁ ≠ e₂ ∧ color e₁ ≠ color e₂ ∧ ∀ e, occurs S e w ↔ (e = e₁ ∨ e = e₂)) := by
  by_cases h : ∃ e, occurs S e w
  · obtain ⟨e,he⟩ := h
    obtain ⟨j,hc⟩ := has_layer S he
    have hiff := occurs_at S j w he.1 hc
    have h0 (h : S.P j.val (data w)) : j.val - 1 < b ∧ 0 < j.val := by
      have : j.val ≠ 0 := fun hz => S.beginFalse _ (hz ▸ h)
      omega
    have h1 (h : S.P (j.val+1) (data w)) : j.val < b := by
      by_contra ho
      have h' : j.val = b := by omega
      exact S.endFalse _ (h' ▸ h)
    right
    suffices ∃ a c, color a ≠ color c ∧ ∀ e, occurs S e w ↔ (e = a ∨ e = c) by
      obtain ⟨a,c,hac,ht⟩ := this
      exact ⟨a,c,fun e => hac (e ▸ rfl),hac,ht⟩
    by_cases ha : S.P j.val (data w) <;> by_cases hb : S.P (j.val+1) (data w)
    · obtain ⟨hl,hp⟩ := h0 ha
      refine ⟨tick b (j.val-1),tick b j.val,?_,fun e => by simp [hiff,ha,hb]⟩
      intro h
      have hv := congrArg Fin.val h
      rw [tick_color hl, tick_color (h1 hb)] at hv
      omega
    · refine ⟨tick b (j.val-1),cross (S.target j),?_,fun e => by simp [hiff,ha,hb]⟩
      intro h
      have hv := congrArg Fin.val h
      rw [tick_color (h0 ha).1,cross_color] at hv
      omega
    · refine ⟨tick b j.val,cross (S.target j),?_,fun e => by simp [hiff,ha,hb]⟩
      intro h
      have hv := congrArg Fin.val h
      rw [tick_color (h1 hb),cross_color] at hv
      omega
    simp [hiff,ha,hb] at he
  exact .inl fun e he => h ⟨e,he⟩

theorem mark_iff (S : Schedule b) (w : Point b) :
    occurs S none w ↔
      w = vertex (S.target.symm none).val (data w) ∧
      ¬ (S.P (S.target.symm none).val (data w) ↔ S.P ((S.target.symm none).val+1) (data w)) := by
  constructor
  · rintro ⟨ht,hc,hd⟩
    refine ⟨?_,hd⟩
    funext k
    rcases k with _|⟨i|i⟩
    · exact ht
    · exact congrFun hc _
    rfl
  rintro ⟨hw,hd⟩
  exact ⟨congrFun hw none,funext fun i => congrFun hw (some (.inl i)),hd⟩

end SmithOdd.ColoredCube
