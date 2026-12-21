module
public import SmithOdd.Program

/-! At an interior command, leave the virtual pair open. The dangling
odd leg carries a separately prescribed color q. This identifies which
side of the split goes to the dummy contact of a child. -/

@[expose] public section
namespace SmithOdd.Tape
open Network Function

variable {V : Type} [DecidableEq V] {p x : V} {a : ℕ → V} {M : ℕ → Wires V}
  {m k : ℕ} {t : Color ℕ} {f : Color V} {q : Bool}

def Cross (m k : ℕ) (q : Bool) (t : Color ℕ) : Prop :=
  t (2*k+1) = q ∧ t (2*k) = t (2*k+2) ∧
  (∀ i < k, t (2*i) = t (2*i+1)) ∧
  (∀ i, k < i → i < m → t (2*i+1) = t (2*i+2))

def crossed (p v : V) (f : Color V) (q : Bool) :=
  update (update f v q) p (f v)

theorem cross_last (ha : ∀ i < k, p ≠ a i) :
    Fixed p a M (k+1) f t ∧ Cross (k+1) k q t ↔
      Fits p a M k k (crossed p (a k) f q) t ∧
      t (2*k+1) = q ∧ t (2*k+2) = f (a k) := by
  have aux (he : t (2*k+1) = q) :
      Fixed p a M k (update f (a k) (t (2*k+1))) t ↔
      Fixed p a M k (crossed p (a k) f q) t := by
    apply fixed_congr _ ha (fun _ _ => rfl)
    intro v hv
    simp [crossed,he,hv]
  have hr : Row p k k (crossed p (a k) f q) t ↔
      t (2*k) = f (a k) ∧ ∀ i < k, t (2*i) = t (2*i+1) := by
    simp only [Row,crossed,update_self]
    apply and_congr_right; intro _
    apply forall_congr'; intro i; apply forall_congr'; intro hi
    rw [ite_eq_left hi]
  unfold Cross Fits
  rw [Fixed,hr]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4,h5,_⟩
    exact ⟨⟨(aux h3).mp h2,h4.trans h1.symm,h5⟩,h3,h1.symm⟩
  · rintro ⟨⟨h1,h2,h3⟩,h4,h5⟩
    exact ⟨⟨h5.symm,(aux h4).mpr h1⟩,h4,h2.trans h5.symm,h3,fun i hi hl => by omega⟩

theorem cross_later (hk : k < m) :
    Fixed p a M (m+1) f t ∧ Cross (m+1) k q t ↔
      (Fixed p a M m f t ∧ Cross m k q t) ∧
      t (2*m+1) = f (a m) ∧ t (2*m+2) = f (a m) := by
  unfold Cross
  rw [Fixed]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4,h5,h6⟩
    have h := (h6 m hk (by omega)).trans h1.symm
    rw [h,update_eq_self] at h2
    exact ⟨⟨h2,h3,h4,h5,fun i hi hl => h6 i hi (by omega)⟩,h,h1.symm⟩
  · rintro ⟨⟨h1,h2,h3,h4,h5⟩,h6,h7⟩
    rw [h6,update_eq_self]
    refine ⟨⟨h7.symm,h1⟩,h2,h3,h4,?_⟩
    intro i hi hl
    by_cases h : i = m
    · subst i; exact h6.trans h7.symm
    · exact h5 i hi (by omega)

theorem cross_extend (hk : k < m) (u v : Bool) (h : Cross m k q t) :
    Cross m k q (extend m t u v) := by
  have he : ∀ i ≤ 2*m, extend m t u v i = t i := fun i hi => by simp [extend,hi]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he _ (by omega)]; exact h.1
  · rw [he _ (by omega),he _ (by omega)]; exact h.2.1
  · intro i hi; rw [he _ (by omega),he _ (by omega)]; exact h.2.2.1 i hi
  · intro i hi hl; rw [he _ (by omega),he _ (by omega)]; exact h.2.2.2 i hi hl

theorem realize_cross (hc : ∀ i < m, Change p (a i) (M i) (M (i+1))) (hk : k < m) :
    (Respects (M k) (crossed p (a k) f q) ↔ ∃ t, Fixed p a M m f t ∧ Cross m k q t) ∧
    (∀ t c, Fixed p a M m f t → Cross m k q t → (∀ v, f v = c) → q = c →
      ∀ i ≤ 2*m, t i = c) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have prev := fun i (hi : i < m) => hc i (by omega)
    have ha := fun i (hi : i < m) => (prev i hi).ne
    by_cases hm : k = m
    · subst m
      obtain ⟨hr,hu⟩ := realizes (f := crossed p (a k) f q) prev le_rfl
      rw [hr]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rintro ⟨s,hs⟩
        refine ⟨extend k s q (f (a k)),(cross_last ha).mpr ?_⟩
        rw [fits_extend le_rfl ha,extend_odd,extend_even]
        exact ⟨hs,rfl,rfl⟩
      · rintro ⟨s,hs⟩
        exact ⟨s,((cross_last ha).mp hs).1⟩
      · intro s c hw hs hf hq i hi
        obtain ⟨ht,h1,h2⟩ := (cross_last ha).mp ⟨hw,hs⟩
        have hi' : i ≤ 2*k ∨ i = 2*k+1 ∨ i = 2*k+2 := by omega
        rcases hi' with h|rfl|rfl
        · exact hu s c ht (fun v => by simp [crossed,update_apply,hf,hq]) i h
        · exact h1.trans hq
        · exact h2.trans (hf _)
    · have hl : k < m := by omega
      obtain ⟨hr,hu⟩ := ih prev hl
      rw [hr]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rintro ⟨s,hs,hx⟩
        refine ⟨extend m s (f (a m)) (f (a m)),(cross_later hl).mpr ?_⟩
        rw [extend_odd,extend_even]
        refine ⟨⟨?_,cross_extend hl _ _ hx⟩,rfl,rfl⟩
        exact (fixed_congr (fun _ _ => rfl) ha
          (fun i hi => by simp [extend,hi])).mpr hs
      · rintro ⟨s,hs⟩
        exact ⟨s,((cross_later hl).mp hs).1⟩
      · intro s c hw hs hf hq i hi
        obtain ⟨⟨ht,hx⟩,h1,h2⟩ := (cross_later hl).mp ⟨hw,hs⟩
        have hi' : i ≤ 2*m ∨ i = 2*m+1 ∨ i = 2*m+2 := by omega
        rcases hi' with h|rfl|rfl
        · exact hu s c ht hx hf hq i h
        · exact h1.trans (hf _)
        · exact h2.trans (hf _)

/-- At j=2k+3 the missing leg of the root is now the dummy terminal
of the attached child. Its color q is independent of the pivot color. -/
def Split (m k : ℕ) (q : Bool) (g : Color ℕ) : Prop :=
  g (2*k+3) = q ∧ ∀ u v, u < v → v < 2*m+6 →
    (Ring.intact (2*m+6) (2*k+3) u v ∨ Ring.bridged (2*m+6) (2*k+3) u v) →
      g u = g v

variable {g : Color ℕ}

theorem split_iff (hk : k < m) : Split m k q g ↔
    g 1 = g (2*m+5) ∧ g (2*m+3) = g (2*m+4) ∧ Cross m k q (body g) := by
  unfold Split Cross body
  simp only [Ring.intact_iff _ _ _ _ (by omega : (2*k+3)%2 = 1),Ring.bridged,
    ite_eq_right (by omega : 2*k+3 ≠ 1),ite_eq_right (by omega : 2*k+3 ≠ 2*m+6-1)]
  constructor
  · rintro ⟨h,hg⟩
    refine ⟨hg _ _ (by omega) (by omega) (by omega),hg _ _ (by omega) (by omega) (by omega),
      h,hg _ _ (by omega) (by omega) (by omega),?_,?_⟩
    · intro i hi; apply hg <;> omega
    · intro i hi hl; apply hg <;> omega
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    refine ⟨h3,?_⟩
    intro u v hu hv hw
    by_cases h : u = 1 ∨ u = 2*k+2 ∨ u = 2*m+3
    · grind
    · by_cases hp : u%2 = 0
      · have hh := h5 ((u-2)/2) (by omega)
        grind
      · have hh := h6 ((u-3)/2) (by omega) (by omega)
        grind

theorem closed_split (hk : k < m) :
    Closed p x a M m f g ∧ Split m k q g ↔
    frame p x m (k+1) f g ∧ g (2*m+3) = f x ∧
      Fixed p a M m f (body g) ∧ Cross m k q (body g) := by
  rw [split_iff hk]
  unfold Closed frame
  simp only [Nat.succ_ne_zero,ite_false]
  constructor
  · rintro ⟨⟨h0,h5,h1,hw⟩,h15,h34,hc⟩
    have he := h34.trans (h1.symm.trans (h15.trans h5))
    rw [he,update_eq_self] at hw
    exact ⟨⟨h0,h5,h1,h1.symm.trans (h15.trans h5)⟩,he,hw,hc⟩
  · rintro ⟨⟨h0,h5,h1,h4⟩,h3,hw,hc⟩
    rw [h3,update_eq_self]
    exact ⟨⟨h0,h5,h1,hw⟩,h1.trans (h4.trans h5.symm),h4.symm,hc⟩

theorem Program.split_spec {start finish : Wires V} (w : Program p x a m M start finish)
    (hk : k < m) :
    (Respects (M k) (crossed p (a k) f q) ↔ ∃ g, Closed p x a M m f g ∧ Split m k q g) ∧
    (∀ g c, Closed p x a M m f g → Split m k q g → (∀ v, f v = c) → q = c →
      ∀ i < 2*m+6, g i = c) := by
  obtain ⟨hr,hu⟩ := realize_cross (f := f) (q := q) w.middle hk
  rw [hr]
  have ha := fun i (hi : i < m) => (w.middle i hi).ne
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨s,hw,hc⟩
    let z := wrap p x m (k+1) f (f x) s
    have hz : ∀ i ≤ 2*m, body z i = s i := wrap_body _ _
    have hfr : frame p x m (k+1) f z ∧ z (2*m+3) = f x := wrap_frame _ _
    refine ⟨z,(closed_split hk).mpr ⟨hfr.1,hfr.2,
      (fixed_congr (fun _ _ => rfl) ha hz).mpr hw,?_⟩⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [hz _ (by omega)]; exact hc.1
    · rw [hz _ (by omega),hz _ (by omega)]; exact hc.2.1
    · intro i hi; rw [hz _ (by omega),hz _ (by omega)]; exact hc.2.2.1 i hi
    · intro i hi hl; rw [hz _ (by omega),hz _ (by omega)]; exact hc.2.2.2 i hi hl
  · rintro ⟨s,hs⟩
    exact ⟨_,((closed_split hk).mp hs).2.2⟩
  · intro s c hw hs hf hq i hi
    obtain ⟨hfr,hz,hw',hx⟩ := (closed_split hk).mp ⟨hw,hs⟩
    by_cases h : 2 ≤ i ∧ i ≤ 2*m+2
    · simpa [body,Nat.sub_add_cancel h.1] using hu _ _ hw' hx hf hq (i-2) (by omega)
    · simp only [frame,Nat.succ_ne_zero,ite_false] at hfr
      grind

/-- When the virtual edge is restored this is the third matching, with
the pivot now paired to b. With a child the terminal color stays free. -/
theorem split_pair {v y b : V} {E : Wires V} (hv : v ≠ p)
    (hy : y ≠ p) (hy' : y ≠ v) (hb : b ≠ p) (hb' : b ≠ v)
    (hf : ∀ e ∈ E, e.1 ≠ p ∧ e.1 ≠ v ∧ e.2 ≠ p ∧ e.2 ≠ v) :
    Respects ((p,y)::(v,b)::E) (crossed p v f q) ↔ f v = f y ∧ q = f b ∧ Respects E f := by
  have aux : Respects E (crossed p v f q) ↔ Respects E f := by
    unfold Respects
    apply forall_congr'; intro e; apply forall_congr'; intro he
    obtain ⟨hu,hv',hw,hz⟩ := hf e he
    simp [crossed,hu,hv',hw,hz]
  simp only [respects_cons,aux]
  simp [crossed,hv,hy,hy',hb,hb']

end SmithOdd.Tape
