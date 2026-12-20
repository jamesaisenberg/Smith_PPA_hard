module
public import SmithOdd.HubPass

/-! A line of disjoint two-terminal regions. Each region's data pairs
the interior and the right end. The programmable matching instead pairs
the interior and a movable left end. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function

variable {n a e i x y : ℕ} {W U V Z : Wiring} {s : Bank} {D : ℕ → Prop} {B : Address}
  {F : Color ℕ} {d : Bank}

abbrev Inside (a e x : ℕ) := a < x ∧ x < e
def labels (a e : ℕ) := (List.range e).filter fun x => decide (a < x)

@[simp] theorem mem_labels : x ∈ labels a e ↔ Inside a e x := by
  simp [labels,Inside,and_comm]

theorem Region.perm (h : Region n a e U) : (ends U).Perm (0 :: labels a e) := by
  apply (List.perm_ext_iff_of_nodup h.sparse.nodup _).mpr
  · simp [h.span,Inside]
  · exact List.nodup_cons.mpr ⟨by simp [Inside],List.nodup_range.filter _⟩

def parity (f : Color ℕ) (l : List ℕ) := (l.map f).foldr Bool.xor false

theorem parity_eq (h : Respects U F) {L : List ℕ} (he : (ends U).Perm (x :: L)) :
    F x = parity F L := by
  let : LeftCommutative Bool.xor := ⟨Bool.xor_left_comm⟩
  have h0 : parity F (ends U) = false := by
    clear he
    induction U with
    | nil => rfl
    | cons c U ih =>
      obtain ⟨hc,hU⟩ := respects_cons.mp h
      change (F c.1 ^^ (F c.2 ^^ parity F (ends U))) = false
      simp [hc,ih hU]
  have hx : parity F (ends U) = (F x ^^ parity F L) := (he.map F).foldr_eq _
  rw [h0] at hx
  cases h1 : F x <;> cases h2 : parity F L <;> simp [h1,h2] at hx ⊢

theorem endpoints_eq (h : Region n a e U) (hd : (ends Z).Perm (e :: labels a e))
    (hu : Respects U F) (hz : Respects Z F) : F 0 = F e :=
  (parity_eq hu h.perm).trans (parity_eq hz hd).symm

def through (a e : ℕ) (Z U : Wiring) :=
  ∀ f : Color ℕ, Respects U f → Respects Z f → ∀ x, Inside a e x → f x = f 0

def judge (B : Address) (d : Bank) (i : ℕ) := through (B i).1 (B i).2 (d i)

structure Line (n : ℕ) (D : ℕ → Prop) (B : Address) (d : Bank) : Prop where
  width : 4 ≤ n
  span : ∀ i, D i → 2 ≤ (B i).1 ∧ (B i).1 < (B i).2 ∧ (B i).2 ≤ n-2
  cover : ∀ x, 2 ≤ x → x < n-2 → ∃ i, D i ∧ (B i).1 ≤ x ∧ x < (B i).2
  left : ∀ i, D i → (B i).1 = 2 ∨ ∃ j, D j ∧ (B j).2 = (B i).1
  last : n-2 = 2 ∨ ∃ j, D j ∧ (B j).2 = n-2
  apart : ∀ i j, D i → D j → i ≠ j → (B i).2 ≤ (B j).1 ∨ (B j).2 ≤ (B i).1
  data : ∀ i, D i → (ends (d i)).Perm ((B i).2 :: labels (B i).1 (B i).2)

def acceptsLine (n : ℕ) (D : ℕ → Prop) (d : Bank) (W : Wiring) :=
  ∀ f : Color ℕ, Respects W f → f 1 = f 2 → f (n-1) = f 0 →
    (∀ i, D i → Respects (d i) f) → ∀ x < n, f x = f 0

def pull (r : ℕ) (f : Color ℕ) := f ∘ localName r

theorem Stores.respects (h : Stores W x U) (hu : Sparse U) (hf : Respects W F) :
    Respects U (pull x F) := by
  rintro ⟨i,j⟩ he
  have hi := (endpoints (Or.inl he)).1
  exact (follow_color hf (localName x i)).trans (congrArg F
    ((h i hi).trans (congrArg (localName x) (partner_of_mem hu.nodup (Or.inl he)))))

theorem Line.local_data (h : Line n D B d) (hi : D i) (hd : Respects (d i) F) (r : ℕ) :
    Respects (d i) (pull r F) := by
  apply (respects_congr (f := pull r F) (g := F) _).mpr hd
  intro x hx
  have h0 := (h.data i hi).mem_iff.mp hx
  have hs := h.span i hi
  simp only [List.mem_cons,mem_labels,Inside] at h0
  simp [pull,localName,show x ≠ 0 by omega]

def viewName (B : Address) (s : Bank) (W : Wiring) (i : ℕ) (r : ℕ → ℕ) :=
  Stores W (r (B i).1) (s i)

structure View (n : ℕ) (D : ℕ → Prop) (B : Address) (s : Bank) (W : Wiring)
    (r : ℕ → ℕ) : Prop where
  cover : Matches n W
  region : ∀ i, D i → Region n (B i).1 (B i).2 (s i)
  store : ∀ i, D i → viewName B s W i r
  endpoint : ∀ i, D i → r (B i).1 = (B i).1 ∨ r (B i).1 = 0 ∨ r (B i).1 = 1
  finish : partner (r (n-2)) W = n-1

variable {r : ℕ → ℕ}

theorem Line.sufficient (h : Line n D B d) (v : View n D B s W r)
    (hr : ∀ f : Color ℕ, Respects W f → f 1 = f 2 → f (n-1) = f 0 →
      (∀ i, D i → f (B i).2 = f (r (B i).1)) → f (r (n-2)) = f (n-1) →
      f 1 = f 0 ∧ ∀ i, D i → f (B i).2 = f 0)
    (ha : Accepts D (judge B d) s) : acceptsLine n D d W := by
  intro f hf h1 h2 hd
  have hv (i : ℕ) (hi : D i) := Stores.respects (v.store i hi) (v.region i hi).sparse hf
  have he (i : ℕ) (hi : D i) : f (B i).2 = f (r (B i).1) := by
    have he := endpoints_eq (v.region i hi) (h.data i hi) (hv i hi) (h.local_data hi (hd i hi) _)
    have hs := h.span i hi
    simpa [pull,localName,show (B i).2 ≠ 0 by omega] using he.symm
  have ht : f (r (n-2)) = f (n-1) := by
    simpa only [v.finish] using follow_color hf (r (n-2))
  obtain ⟨hx,hy⟩ := hr f hf h1 h2 he ht
  have hs : f (n-2) = f 0 := by
    rcases h.last with heq|⟨j,hj,heq⟩
    · rw [heq,← h1,hx]
    · rw [← heq,hy j hj]
  intro x hxn
  by_cases hw : x < 2 ∨ n-2 ≤ x
  · have hn := h.width
    rcases (show x = 0 ∨ x = 1 ∨ x = n-2 ∨ x = n-1 by omega) with h|h|h|h
    · rw [h]
    · rw [h,hx]
    · rw [h,hs]
    · rw [h,h2]
  obtain ⟨i,hi,ha',hb'⟩ := h.cover x (by omega) (by omega)
  by_cases hxa : x = (B i).1
  · rcases h.left i hi with ha|⟨j,hj,hj'⟩
    · rw [hxa,ha,← h1,hx]
    · rw [hxa,← hj',hy j hj]
  have ht := ha i hi _ (hv i hi) (h.local_data hi (hd i hi) _) x ⟨by omega,hb'⟩
  simpa only [pull,comp_apply,localName,show x ≠ 0 by omega,ite_false,ite_true,← he i hi,hy i hi]
    using ht

theorem Line.necessary (h : Line n D B d) (v : View n D B s W r)
    (ha : acceptsLine n D d W) : Accepts D (judge B d) s := by
  intro i hi f hf hd
  let a := (B i).1
  let e := (B i).2
  let g := fun x => if Inside a e x then f x else f 0
  have hs : 2 ≤ a ∧ a < e ∧ e ≤ n-2 := h.span i hi
  have hp := endpoints_eq (v.region i hi) (h.data i hi) hf hd
  have h0 : g 0 = f 0 := by simp [g,Inside]
  have h1 : g 1 = f 0 := by simp [g,Inside,show ¬ a < 1 by omega]
  have h2 : g 2 = f 0 := by simp [g,Inside,show ¬ a < 2 by omega]
  have hy : g (n-1) = f 0 := by simp [g,Inside,show ¬ n-1 < e by omega]
  have hd' (j : ℕ) (hj : D j) : Respects (d j) g := by
    by_cases hji : j = i
    · subst j
      apply (respects_congr (f := g) (g := f) _).mpr hd
      intro x hx
      rcases List.mem_cons.mp ((h.data i hi).mem_iff.mp hx) with hxe|hxe
      · subst x
        change g e = f e
        simpa [g,Inside] using hp
      · exact ite_eq_left (mem_labels.mp hxe)
    have hu (x : ℕ) (hx : x ∈ ends (d j)) : g x = f 0 := by
      have hh := (h.data j hj).mem_iff.mp hx
      simp only [List.mem_cons,mem_labels,Inside] at hh
      have hr := h.apart j i hj hi hji
      have hs' := h.span j hj
      exact ite_eq_right (by unfold Inside a e; omega)
    intro edge he
    have hm := endpoints (Or.inl he)
    exact (hu _ hm.1).trans (hu _ hm.2).symm
  have hg (x : ℕ) (hx : Inside a e x) : g x = g (partner x W) := by
    have hm := (v.region i hi).span x |>.mpr (Or.inr hx)
    have hne : x ≠ 0 := by unfold Inside at hx; omega
    have hstore := v.store i hi x hm
    rw [localName,ite_eq_right hne] at hstore
    have hm' := (v.region i hi).span _ |>.mp (endpoints (partner_mem hm)).2
    have hx' : g x = f x := ite_eq_left hx
    rw [hx',follow_color hf x,hstore]
    rcases hm' with hz|hh
    · rw [hz,localName,ite_eq_left rfl]
      rcases v.endpoint i hi with h|h|h
      · rw [h]; simp [g,a,Inside]
      · rw [h,h0]
      · rw [h,h1]
    · rw [localName,ite_eq_right (show partner x (s i) ≠ 0 by omega)]
      exact (ite_eq_left (show Inside a e (partner x (s i)) from hh)).symm
  have hw : Respects W g := by
    rintro ⟨x,y⟩ hxy
    by_cases hx : Inside a e x
    · simpa [partner_of_mem v.cover.nodup (Or.inl hxy)] using hg x hx
    by_cases hy : Inside a e y
    · simpa [partner_of_mem v.cover.nodup (Or.inr hxy)] using (hg y hy).symm
    simp [g,hx,hy]
  intro x hx
  have hxn : x < n := by change Inside a e x at hx; unfold Inside at hx; omega
  have hh := ha g hw (h1.trans h2.symm) (hy.trans h0.symm) hd' x hxn
  exact (ite_eq_left (show Inside a e x from hx)).symm.trans (hh.trans h0)

end SmithOdd.Pairing.Schedule
