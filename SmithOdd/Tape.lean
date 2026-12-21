module
public import SmithOdd.Connectivity

/-!
The linear part of the matching program. Each instruction splits one
external wire into two legs. Its position relative to the moving pivot
determines whether the split is bypassed or the instruction is executed.
The anchoring assertion rules out internal circuits invisible at the boundary.
-/
@[expose] public section
namespace SmithOdd.Tape
open Network Function

variable {V : Type} [DecidableEq V]

def tie (p a : V) (f : Color V) (q : Bool) : Color V :=
  update (update f a q) p q

/-- The change replaces (p,x),(a,b) by (p,a),(x,b).
The old coloring at the two severed contacts is the same bit q. -/
structure Change (p a : V) (M N : Wires V) : Prop where
  ne : p ≠ a
  move : ∀ f, Respects N f ↔ f p = f a ∧ ∃ q, Respects M (tie p a f q)
  anchor : ∀ f q c, (∀ v, f v = c) → Respects M (tie p a f q) → q = c

theorem pivot {p x a b : V} {E : Wires V}
    (hpa : p ≠ a) (hxp : x ≠ p) (hxa : x ≠ a) (hbp : b ≠ p) (hba : b ≠ a)
    (hf : ∀ e ∈ E, e.1 ≠ p ∧ e.1 ≠ a ∧ e.2 ≠ p ∧ e.2 ≠ a) :
    Change p a ((p,x)::(a,b)::E) ((p,a)::(x,b)::E) := by
  have aux (f : Color V) (q : Bool) :
      Respects E (tie p a f q) ↔ Respects E f := by
    unfold Respects
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    obtain ⟨hu,hv,hw,hz⟩ := hf e he
    simp [tie,hu,hv,hw,hz]
  refine ⟨hpa, ?_, ?_⟩
  · intro f
    simp only [respects_cons, aux]
    simp [tie,hpa.symm,hxp,hxa,hbp,hba]
  · intro f q c hfc h
    have hq := (respects_cons.mp h).1
    simpa [tie,hxp,hxa,hfc] using hq

variable (p : V) (a : ℕ → V) (M : ℕ → Wires V)

/-- Fixed leg connections, from the last split back to the original wires. -/
def Fixed : ℕ → Color V → Color ℕ → Prop
  | 0, f, g => Respects (M 0) (update f p (g 0))
  | i+1, f, g => f (a i) = g (2*i+2) ∧ Fixed i (update f (a i) (g (2*i+1))) g

/-- Row r of a tape of m instructions. -/
def Row (m r : ℕ) (f : Color V) (g : Color ℕ) : Prop :=
  g (2*r) = f p ∧ ∀ i < m, if i < r then g (2*i) = g (2*i+1)
    else g (2*i+1) = g (2*i+2)

def Fits (m r : ℕ) (f : Color V) (g : Color ℕ) : Prop :=
  Fixed p a M m f g ∧ Row p m r f g

variable {p a M} {m r : ℕ} {g g' : Color ℕ} {f f' : Color V}

theorem fixed_congr (hf : ∀ v, v ≠ p → f v = f' v)
    (ha : ∀ i < m, p ≠ a i) (hg : ∀ i ≤ 2*m, g i = g' i) :
    Fixed p a M m f g ↔ Fixed p a M m f' g' := by
  induction m generalizing f f' with
  | zero =>
    have e : update f p (g 0) = update f' p (g' 0) := by
      funext v
      by_cases h : v = p
      · subst v; simp [hg 0 (by omega)]
      · simp [h,hf v h]
    simp only [Fixed,e]
  | succ m ih =>
    rw [Fixed,Fixed,hf _ (ha m (by omega)).symm,hg _ (by omega : 2*m+2 ≤ 2*(m+1))]
    apply and_congr_right
    intro _
    apply ih _ (fun i h => ha i (by omega)) (fun i h => hg i (by omega))
    intro v hv
    by_cases h : v = a m
    · subst v; simp [hg (2*m+1) (by omega)]
    · simp [h,hf v hv]

theorem fits_congr (hr : r ≤ m) (ha : ∀ i < m, p ≠ a i)
    (hg : ∀ i ≤ 2*m, g i = g' i) :
    Fits p a M m r f g ↔ Fits p a M m r f g' := by
  unfold Fits Row
  rw [fixed_congr (fun _ _ => rfl) ha hg, hg (2*r) (by omega)]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun h => ?_
  rw [hg (2*i) (by omega),hg (2*i+1) (by omega),hg (2*i+2) (by omega)]

theorem bypass (hr : r ≤ m) :
    Fits p a M (m+1) r f g ↔
    Fits p a M m r f g ∧ f (a m) = g (2*m+1) ∧ f (a m) = g (2*m+2) := by
  unfold Fits Row
  rw [Fixed, Nat.forall_lt_succ_right, ite_eq_right (by omega : ¬m < r)]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
    have he := h1.trans h5.symm
    rw [← he, update_eq_self] at h2
    exact ⟨⟨h2,h3,h4⟩,he,h1⟩
  · rintro ⟨⟨h2,h3,h4⟩,he,h1⟩
    rw [← he, update_eq_self]
    exact ⟨⟨h1,h2⟩,h3,h4,h1⟩

theorem execute (ha : ∀ i < m, p ≠ a i) :
    Fits p a M (m+1) (m+1) f g ↔
    Fits p a M m m (tie p (a m) f (g (2*m+1))) g ∧
      f p = f (a m) ∧ f (a m) = g (2*m+2) := by
  have eq : Fixed p a M m (update f (a m) (g (2*m+1))) g ↔
      Fixed p a M m (tie p (a m) f (g (2*m+1))) g :=
    fixed_congr (fun v hv => by simp [tie,hv]) ha (fun _ _ => rfl)
  unfold Fits Row
  rw [Fixed, eq, Nat.forall_lt_succ_right, Nat.mul_succ]
  simp only [tie, update_self]
  have aux : (∀ i < m, if i < m+1 then g (2*i) = g (2*i+1)
      else g (2*i+1) = g (2*i+2)) ↔
      (∀ i < m, if i < m then g (2*i) = g (2*i+1)
      else g (2*i+1) = g (2*i+2)) := by
    apply forall_congr'; intro i; apply forall_congr'; intro h
    rw [ite_eq_left h, ite_eq_left (by omega : i < m+1)]
  rw [aux, ite_eq_left (by omega : m < m+1)]
  grind

/-- Extend a coloring without making any choices about unused indices. -/
def extend (m : ℕ) (g : Color ℕ) (u v : Bool) (i : ℕ) : Bool :=
  if i ≤ 2*m then g i else if i = 2*m+1 then u else v

theorem extend_odd (u v : Bool) : extend m g u v (2*m+1) = u := by
  simp [extend]

theorem extend_even (u v : Bool) : extend m g u v (2*m+2) = v := by
  simp [extend]

theorem fits_extend (hr : r ≤ m) (ha : ∀ i < m, p ≠ a i) (u v : Bool) :
    Fits p a M m r f (extend m g u v) ↔ Fits p a M m r f g :=
  fits_congr hr ha fun i hi => by simp [extend,hi]

/-- At any row the boundary sees exactly that stage's matching.
Every monochromatic boundary forces the entire tape to that same color. -/
theorem realizes (hc : ∀ i < m, Change p (a i) (M i) (M (i+1))) (hr : r ≤ m) :
    (Respects (M r) f ↔ ∃ t, Fits p a M m r f t) ∧
    (∀ t c, Fits p a M m r f t → (∀ v, f v = c) → ∀ i ≤ 2*m, t i = c) := by
  induction m generalizing f r with
  | zero =>
    have h : r = 0 := by omega
    subst r
    simp only [Fits,Fixed,Row,Nat.mul_zero]
    refine ⟨⟨fun h => ⟨fun _ => f p, by simpa, rfl, by simp⟩, ?_⟩, ?_⟩
    · rintro ⟨t,h,he,_⟩
      rwa [he,update_eq_self] at h
    · rintro t c ⟨_,he,_⟩ h i hi
      obtain rfl : i = 0 := by omega
      exact he.trans (h p)
  | succ m ih =>
    have prev := fun i (hi : i < m) => hc i (by omega)
    have ha := fun i (hi : i < m) => (prev i hi).ne
    by_cases h : r ≤ m
    · obtain ⟨he,hu⟩ := ih (f := f) prev h
      rw [he]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rintro ⟨t,ht⟩
        refine ⟨extend m t (f (a m)) (f (a m)), (bypass h).mpr ?_⟩
        rw [fits_extend h ha,extend_odd,extend_even]
        exact ⟨ht,rfl,rfl⟩
      · rintro ⟨t,ht⟩
        exact ⟨t,((bypass h).mp ht).1⟩
      · intro t c ht hf i hi
        obtain ⟨h0,h1,h2⟩ := (bypass h).mp ht
        have hi' : i ≤ 2*m ∨ i = 2*m+1 ∨ i = 2*m+2 := by omega
        rcases hi' with h'|rfl|rfl
        · exact hu t c h0 hf i h'
        · exact h1.symm.trans (hf _)
        · exact h2.symm.trans (hf _)
    · obtain rfl : r = m+1 := by omega
      have step := hc m (by omega)
      have old := fun z => ih (f := z) prev (le_refl m)
      rw [step.move]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rintro ⟨he,q,hq⟩
        obtain ⟨t,ht⟩ := (old _).1.mp hq
        refine ⟨extend m t q (f (a m)), (execute ha).mpr ?_⟩
        rw [extend_odd,extend_even,fits_extend le_rfl ha]
        exact ⟨ht,he,rfl⟩
      · rintro ⟨t,ht⟩
        obtain ⟨h0,h1,_⟩ := (execute ha).mp ht
        exact ⟨h1,_,(old _).1.mpr ⟨t,h0⟩⟩
      · intro t c ht hf i hi
        obtain ⟨h0,_,h2⟩ := (execute ha).mp ht
        have hq := step.anchor f _ c hf ((old _).1.mpr ⟨t,h0⟩)
        have hi' : i ≤ 2*m ∨ i = 2*m+1 ∨ i = 2*m+2 := by omega
        rcases hi' with h'|rfl|rfl
        · apply (old _).2 t c h0 _ i h'
          intro v
          simp [tie,update_apply,hq,hf]
        · exact hq
        · exact h2.symm.trans (hf _)

end SmithOdd.Tape
