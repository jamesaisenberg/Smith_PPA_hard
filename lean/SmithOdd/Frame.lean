module
public import SmithOdd.Tape
public import SmithOdd.RingExit

/-! Close the linear tape into a ring of size 2m+6. Ring positions
2 through 2m+2 are the tape. The other positions implement the
inverse first move and the last move at the same contact x. -/

@[expose] public section
namespace SmithOdd.Tape
open Network Function

def body (g : Color ℕ) (i : ℕ) := g (i+2)

def Ends (m k : ℕ) (g : Color ℕ) : Prop :=
  if k = 0 then g 0 = g (2*m+5) ∧ g 1 = g 2 ∧ g (2*m+3) = g (2*m+4)
  else if k ≤ m+1 then
    g 0 = g (2*k) ∧ g 1 = g (2*m+5) ∧ g (2*m+3) = g (2*m+4)
  else if k = m+2 then
    g 0 = g (2*m+4) ∧ g 1 = g (2*m+5) ∧ g (2*m+2) = g (2*m+3)
  else g 0 = g 1 ∧ g (2*m+4) = g (2*m+5) ∧ g (2*m+2) = g (2*m+3)

def Steps (m k : ℕ) (g : Color ℕ) : Prop :=
  ∀ i < m, if i+1 < k then g (2*i+2) = g (2*i+3) else g (2*i+3) = g (2*i+4)

def Phase (m k : ℕ) (g : Color ℕ) : Prop :=
  Ring.Uniform (2*m+6) id (Ring.row (2*m+6) (2*k)) g

variable {m k : ℕ} {g : Color ℕ}

theorem phase_iff (hk : k ≤ m+3) : Phase m k g ↔ Ends m k g ∧ Steps m k g := by
  unfold Phase Ring.Uniform Ring.row Ends Steps
  simp only [id_eq]
  constructor
  · intro h
    constructor
    · split_ifs <;> refine ⟨h _ _ (by omega) (by omega) ?_, h _ _ (by omega) (by omega) ?_,
        h _ _ (by omega) (by omega) ?_⟩ <;> split_ifs <;> omega
    · intro i hi
      split <;> apply h <;> first | omega | split_ifs <;> omega
  · rintro ⟨he,hs⟩ u v hu hv hw
    by_cases h : u = 0 ∨ u = 1 ∨ u = 2*m+3 ∨ u = 2*m+4 ∨ (u = 2*m+2 ∧ k > m+1)
    · split_ifs at he hw <;> grind
    · by_cases hp : u%2 = 0
      · have hh := hs ((u-2)/2) (by split_ifs at hw <;> omega)
        split_ifs at hh hw <;> grind
      · have hh := hs ((u-3)/2) (by omega)
        split_ifs at hh hw <;> grind

variable {V : Type} [DecidableEq V] {p x : V} {a : ℕ → V} {M : ℕ → Wires V} {f : Color V}

def Closed (p x : V) (a : ℕ → V) (M : ℕ → Wires V)
    (m : ℕ) (f : Color V) (g : Color ℕ) : Prop :=
  g 0 = f p ∧ g (2*m+5) = f x ∧ g 1 = g (2*m+4) ∧
  Fixed p a M m (update f x (g (2*m+3))) (body g)

def outer (m k : ℕ) := k = 0 ∨ m+1 < k
instance (m k : ℕ) : Decidable (outer m k) := by unfold outer; infer_instance

def stage (m k : ℕ) := min (k-1) m

def frame (p x : V) (m k : ℕ) (f : Color V) (g : Color ℕ) : Prop :=
  g 0 = f p ∧ g (2*m+5) = f x ∧ g 1 = g (2*m+4) ∧
  g (2*m+4) = (if k = 0 then g (2*m+3) else f x)

def view (p x : V) (m k : ℕ) (f : Color V) (q : Bool) : Color V :=
  if outer m k then tie p x f q else f

private theorem steps_iff : Steps m k g ↔
    ∀ i < m, if i < stage m k then body g (2*i) = body g (2*i+1)
      else body g (2*i+1) = body g (2*i+2) := by
  unfold Steps stage body
  apply forall_congr'; intro i; apply forall_congr'; intro hi
  split_ifs <;> grind

private theorem ends_iff (hk : k ≤ m+3) :
    (g 0 = f p ∧ g (2*m+5) = f x ∧ g 1 = g (2*m+4) ∧ Ends m k g) ↔
    frame p x m k f g ∧ (if outer m k then f p = f x else g (2*m+3) = f x) ∧
      body g (2 * stage m k) = view p x m k f (g (2*m+3)) p := by
  unfold frame Ends body stage view outer
  split_ifs <;> (try simp only [tie, update_self]) <;> grind

theorem closed_iff (ha : ∀ i < m, p ≠ a i) (hk : k ≤ m+3) :
    Closed p x a M m f g ∧ Phase m k g ↔
      frame p x m k f g ∧ (if outer m k then f p = f x else g (2*m+3) = f x) ∧
      Fits p a M m (stage m k) (view p x m k f (g (2*m+3))) (body g) := by
  have aux (h : if outer m k then f p = f x else g (2*m+3) = f x) :
      Fixed p a M m (update f x (g (2*m+3))) (body g) ↔
      Fixed p a M m (view p x m k f (g (2*m+3))) (body g) := by
    apply fixed_congr _ ha (fun _ _ => rfl)
    intro v hv
    unfold view
    split_ifs at * with ho
    · simp [tie,hv]
    · rw [h,update_eq_self]
  rw [phase_iff hk,steps_iff]
  unfold Closed Fits Row
  have he := ends_iff (p := p) (x := x) (f := f) (g := g) hk
  constructor
  · rintro ⟨⟨h0,h5,h1,hw⟩,hend,hs⟩
    obtain ⟨hfr,hq,hr⟩ := he.mp ⟨h0,h5,h1,hend⟩
    exact ⟨hfr,hq,(aux hq).mp hw,hr,hs⟩
  · rintro ⟨hfr,hq,hw,hr,hs⟩
    obtain ⟨h0,h5,h1,hend⟩ := he.mpr ⟨hfr,hq,hr⟩
    exact ⟨⟨h0,h5,h1,(aux hq).mpr hw⟩,hend,hs⟩

def wrap (p x : V) (m k : ℕ) (f : Color V) (q : Bool) (t : Color ℕ) (i : ℕ) : Bool :=
  if i = 0 then f p else if i = 2*m+5 then f x else if i = 2*m+3 then q
  else if i = 1 ∨ i = 2*m+4 then (if k = 0 then q else f x) else t (i-2)

omit [DecidableEq V] in
theorem wrap_frame (q : Bool) (t : Color ℕ) :
    frame p x m k f (wrap p x m k f q t) ∧ wrap p x m k f q t (2*m+3) = q := by
  unfold frame
  simp [wrap]

omit [DecidableEq V] in
theorem wrap_body (q : Bool) (t : Color ℕ) :
    ∀ i ≤ 2*m, body (wrap p x m k f q t) i = t i := by
  intro i hi
  unfold body wrap
  split_ifs <;> grind

omit [DecidableEq V] in
private theorem frame_constant {c : Bool} (hfr : frame p x m k f g)
    (hf : ∀ v, f v = c) (hq : g (2*m+3) = c) (ht : ∀ i ≤ 2*m, body g i = c) :
    ∀ i < 2*m+6, g i = c := by
  unfold frame at hfr
  intro i hi
  by_cases h : 2 ≤ i ∧ i ≤ 2*m+2
  · simpa [body, Nat.sub_add_cancel h.1] using ht (i-2) (by omega)
  · split_ifs at hfr <;> grind

/-- Middle matchings M 0,...,M m are visited in that order. Both
endpoints are obtained by a change at x, read backwards at the start. -/
structure Program (p x : V) (a : ℕ → V) (m : ℕ) (M : ℕ → Wires V)
    (start finish : Wires V) : Prop where
  first : Change p x (M 0) start
  middle : ∀ i < m, Change p (a i) (M i) (M (i+1))
  last : Change p x (M m) finish

def atRow (M : ℕ → Wires V) (start finish : Wires V) (m k : ℕ) : Wires V :=
  if k = 0 then start else if k ≤ m+1 then M (k-1) else finish

variable {start finish : Wires V}

theorem Program.outer_change (w : Program p x a m M start finish) (ho : outer m k) :
    Change p x (M (stage m k)) (atRow M start finish m k) := by
  unfold stage atRow
  rcases ho with h|h
  · subst k
    simpa using w.first
  · rw [ite_eq_right (by omega : k ≠ 0),ite_eq_right (by omega : ¬ k ≤ m+1),
      min_eq_right (by omega : m ≤ k-1)]
    exact w.last

omit [DecidableEq V] in
theorem inner_eq (ho : ¬outer m k) :
    atRow M start finish m k = M (stage m k) := by
  unfold outer at ho
  unfold atRow stage
  rw [ite_eq_right (by omega : k ≠ 0),ite_eq_left (by omega : k ≤ m+1),
      min_eq_left (by omega : k-1 ≤ m)]

theorem Program.realizes_row (w : Program p x a m M start finish) (hk : k ≤ m+3) :
    (Respects (atRow M start finish m k) f ↔ ∃ g, Closed p x a M m f g ∧ Phase m k g) ∧
    (∀ g c, Closed p x a M m f g → Phase m k g → (∀ v, f v = c) →
      ∀ i < 2*m+6, g i = c) := by
  have ha : ∀ i < m, p ≠ a i := fun i hi => (w.middle i hi).ne
  have hs : stage m k ≤ m := min_le_right _ _
  have spec := fun z => realizes (f := z) w.middle hs
  have build (q : Bool) (h : if outer m k then f p = f x else q = f x)
      (hm : Respects (M (stage m k)) (view p x m k f q)) :
      ∃ g, Closed p x a M m f g ∧ Phase m k g := by
    obtain ⟨t,ht⟩ := (spec _).1.mp hm
    refine ⟨wrap p x m k f q t,(closed_iff ha hk).mpr ?_⟩
    obtain ⟨hfr,hq⟩ := wrap_frame (p := p) (x := x) (f := f) (m := m) (k := k) q t
    rw [hq]
    exact ⟨hfr,h,(fits_congr hs ha (wrap_body q t)).mpr ht⟩
  constructor
  · constructor
    · intro hr
      by_cases ho : outer m k
      · obtain ⟨he,q,hq⟩ := ((w.outer_change ho).move f).mp hr
        apply build q <;> simp [view,ho,he,hq]
      · rw [inner_eq ho] at hr
        apply build (f x) <;> simp [view,ho,hr]
    · rintro ⟨t,ht⟩
      obtain ⟨_,he,hfit⟩ := (closed_iff ha hk).mp ht
      have hr := (spec _).1.mpr ⟨_,hfit⟩
      by_cases ho : outer m k
      · simp only [ho,ite_true,view] at he hr
        exact ((w.outer_change ho).move f).mpr ⟨he,_,hr⟩
      · simpa [view,ho,inner_eq ho] using hr
  · intro t c hw hp hf
    obtain ⟨hfr,he,hfit⟩ := (closed_iff ha hk).mp ⟨hw,hp⟩
    have hq : t (2*m+3) = c := by
      by_cases ho : outer m k
      · simp only [view,ho,ite_true] at hfit
        exact (w.outer_change ho).anchor f _ _ hf ((spec _).1.mpr ⟨_,hfit⟩)
      · simpa [ho,hf] using he
    apply frame_constant hfr hf hq
    apply (spec _).2 _ _ hfit
    intro v
    unfold view
    split <;> simp [tie,update_apply,hq,hf]

end SmithOdd.Tape
