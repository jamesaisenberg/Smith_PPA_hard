module
public import SmithOdd.LeafRaw
public import SmithOdd.HubOutcome

/-! Change a single storage ring while keeping all other rows, including
active rows on other children. The open boundary colors are arbitrary.
A condition on interior colors excludes invisible closed components. -/
@[expose] public section
namespace SmithOdd.Hub.Raw
open Network Pairing

variable (R : Raw) (y : ℕ)

/-- The vertices retained upon deleting just the positions of child y. -/
def Outside (x : ℕ) : Prop :=
  x = 0 ∨ x ∈ ends R.bridges ∨
    ∃ i ∈ R.B.rings, i ≠ y ∧ ∃ k < R.B.size i, x = R.B.pos i k

theorem outside_zero : R.Outside y 0 := .inl rfl

theorem outside_parent (j : ℕ) (hj : j ∈ R.B.rings) (hy : y ∈ R.B.children) :
    R.Outside y (R.B.parent j) := by
  rcases R.B.mem_rings.mp hj with rfl|hc
  · exact .inl (by simp [Board.parent])
  · exact .inr (.inr ⟨_,R.B.root,Ne.symm (R.B.child_ne hy),j,R.B.bound j hc,
      by simp [Board.parent,R.B.child_ne hc]⟩)

theorem outside_pos {i k : ℕ} (hi : i ∈ R.B.rings) (hn : i ≠ y) (hk : k < R.B.size i) :
    R.Outside y (R.B.pos i k) := .inr (.inr ⟨_,hi,hn,k,hk,rfl⟩)

theorem outside_ne (hy : y ∈ R.B.children) {x k : ℕ} (hx : R.Outside y x)
    (hk : k < R.B.size y) : x ≠ R.B.pos y k := by
  rcases hx with rfl|hb|⟨j,hj,hn,l,hl,rfl⟩
  · exact (R.B.pos_ne _ _).symm
  · rintro rfl
    exact R.fresh _ hb (R.B.pos_mem (R.B.child hy) hk)
  · exact fun he => hn ((R.B.pos_eq hj hl (R.B.child hy) hk).mp he).1

/-- An arbitrary assignment on the deleted ring can be combined with
unchanged outside colors. -/
theorem fill (hy : y ∈ R.B.children) (f t : Color ℕ) :
    ∃ g : Color ℕ, (∀ x, R.Outside y x → g x = f x) ∧
        ∀ k < R.B.size y, g (R.B.pos y k) = t k := by
  classical
  let I (x : ℕ) := ∃ k < R.B.size y, x = R.B.pos y k
  let g := fun x => if h : I x then t h.choose else f x
  refine ⟨g,?_,?_⟩
  · intro x hx
    have hn : ¬ I x := by
      rintro ⟨_,hk,he⟩
      exact R.outside_ne y hy hx hk he
    simp [g,hn]
  · intro k hk
    have h : I (R.B.pos y k) := ⟨k,hk,rfl⟩
    unfold g
    rw [dite_eq_left h]
    exact congrArg t ((R.B.pos_eq (R.B.child hy) hk (R.B.child hy)
      h.choose_spec.1).mp h.choose_spec.2).2.symm

def Part (W : Pairing.Wiring) (v : Bool) (f : Color ℕ) :=
  Respects W f ∧ f (R.B.pos y 0) = f (R.B.parent y) ∧
    Ring.Uniform (R.B.size y) (R.B.pos y) (Mode.rowAt (R.B.size y) 0 v) f

/-- W includes the child wires and any delegated pairs. E only tests
the terminal colors in the outside network. -/
structure Passive (W : Pairing.Wiring) (E : Bool → Color ℕ → Prop) : Prop where
  project : ∀ v f, R.Part y W v f → E v f
  extend : ∀ v f, E v f → ∃ g, R.Part y W v g ∧ ∀ x, R.Outside y x → g x = f x
  anchor : ∀ v f c, R.Part y W v f → (∀ x, R.Outside y x → f x = c) →
    ∀ k < R.B.size y, f (R.B.pos y k) = c

/-- The other wires include the bridges. Equality of constraints suffices
for splitting the lists, so the list order and endpoint orientations vary. -/
structure Split (U W : Pairing.Wiring) : Prop where
  child : y ∈ R.B.children
  external : ∀ x ∈ ends U, R.Outside y x
  wires : ∀ f, Respects (R.wires ++ R.bridges) f ↔ Respects U f ∧ Respects W f

structure Rest (U : Pairing.Wiring) (d : Move) (b : ℕ → Bool) (f : Color ℕ) : Prop where
  wires : Respects U f
  links : ∀ i ∈ R.B.rings, i ≠ y → f (R.B.parent i) = f (R.B.pos i 0)
  ring : ∀ i ∈ R.B.rings, i ≠ y →
    Ring.Uniform (R.B.size i) (R.B.pos i) (Mode.rowAt (R.B.size i) (d.atRing i) (b i)) f

def Reduced (U : Pairing.Wiring) (E : Bool → Color ℕ → Prop) (d : Move) (b : ℕ → Bool) :=
  ∀ f, R.Rest y U d b f → E (b y) f → ∀ x, R.Outside y x → f x = f 0

variable {R y} {U W : Pairing.Wiring} {E : Bool → Color ℕ → Prop}
    {d : Move} {b : ℕ → Bool} {f g : Color ℕ}

theorem Rest.congr (h : R.Rest y U d b f) (sp : R.Split y U W)
    (he : ∀ x, R.Outside y x → g x = f x) : R.Rest y U d b g := by
  refine ⟨agree_on_ends h.wires (fun x hx => he _ (sp.external x hx)),?_,?_⟩
  · intro i hi hn
    rw [he _ (R.outside_parent y i hi sp.child),
      he _ (R.outside_pos y hi hn (R.B.zero_lt hi)),h.links i hi hn]
  · intro i hi hn k l hkl hl hm
    rw [he _ (R.outside_pos y hi hn (lt_trans hkl hl)),he _ (R.outside_pos y hi hn hl)]
    exact h.ring i hi hn k l hkl hl hm

theorem Split.decompose (sp : R.Split y U W) (hn : d.ring ≠ y) :
    R.Rows d b f ∧ Respects (R.wires ++ R.bridges) f ↔
      R.Rest y U d b f ∧ R.Part y W (b y) f := by
  have hy := R.B.child sp.child
  have h0 : d.atRing y = 0 := by simp [Move.atRing,Ne.symm hn,R.B.child_ne sp.child]
  rw [sp.wires]
  constructor
  · rintro ⟨h,hu,hw⟩
    exact ⟨⟨hu,fun i hi _ => h.links i hi,fun i hi _ => h.ring i hi⟩,hw,
      (h.links _ hy).symm,by simpa only [h0] using h.ring y hy⟩
  · rintro ⟨hr,hw,he,hp⟩
    refine ⟨⟨?_,?_⟩,hr.wires,hw⟩
    · intro i hi
      by_cases h : i = y
      · subst i; rwa [h0]
      exact hr.ring i hi h
    · intro i hi
      by_cases h : i = y
      · subst i; exact he.symm
      exact hr.links i hi h

theorem Split.reduce (sp : R.Split y U W) (hp : R.Passive y W E) (hn : d.ring ≠ y) :
    R.Accept d b ↔ R.Reduced y U E d b := by
  constructor
  · intro h f ht he x hx
    obtain ⟨g,hg,hf⟩ := hp.extend _ _ he
    obtain ⟨hr,hw⟩ := (sp.decompose hn).mpr ⟨ht.congr sp hf,hg⟩
    rw [← hf x hx,← hf 0 (R.outside_zero y)]
    apply h g hr hw
    rcases hx with rfl|hb|⟨i,hi,_,k,hk,rfl⟩
    · exact List.mem_append_left _ R.B.zero_core
    · exact List.mem_append_right _ (by rw [ends_append]; exact List.mem_append_right _ hb)
    · exact List.mem_append_left _ (R.B.pos_mem hi hk)
  · intro h f hr hw x hx
    obtain ⟨ht,hp'⟩ := (sp.decompose hn).mp ⟨hr,hw⟩
    have he := h f ht (hp.project _ _ hp')
    have core (z : ℕ) (hz : z ∈ R.B.core.vertices) : f z = f 0 := by
      rcases (R.B.mem_core z).mp hz with rfl|⟨i,hi,k,hk,rfl⟩
      · rfl
      by_cases h : i = y
      · subst i; exact hp.anchor _ _ _ hp' he _ hk
      exact he _ (R.outside_pos y hi h hk)
    rcases List.mem_append.mp hx with hc|hc
    · exact core _ hc
    rw [ends_append,List.mem_append,R.layout.cover.mem_iff,List.mem_append] at hc
    rcases hc with (hb|hf)|hb
    · exact he x (.inr (.inl hb))
    · exact core _ (R.B.free_core hf)
    · exact he x (.inr (.inl hb))


/-- Ring numbers are slots of the root. The two children lists coincide.
Only the length of the selected child can change. -/
structure Frame (R S : Raw) (y : ℕ) : Prop where
  child : y ∈ R.B.children
  ids : R.B.children = S.B.children
  size : ∀ i ∈ R.B.rings, i ≠ y → R.B.size i = S.B.size i
  label : ∀ i ∈ R.B.rings, i ≠ y → ∀ k < R.B.size i, R.B.pos i k = S.B.pos i k
  joints : R.bridges = S.bridges

namespace Frame
variable {S : Raw} (h : Frame R S y)
include h

theorem rings : R.B.rings = S.B.rings := by rw [Board.rings,h.ids,Board.rings]

theorem symm : Frame S R y := by
  refine ⟨h.ids ▸ h.child,h.ids.symm,?_,?_,h.joints.symm⟩
  · intro i hi hn
    exact (h.size i (h.rings.symm ▸ hi) hn).symm
  · intro i hi hn k hk
    have hm := h.rings.symm ▸ hi
    exact (h.label i hm hn k (by rwa [h.size i hm hn])).symm

theorem parent {i : ℕ} (hi : i ∈ R.B.rings) :
    R.B.parent i = S.B.parent i := by
  rcases R.B.mem_rings.mp hi with rfl|hi
  · rfl
  simp only [Board.parent,ite_eq_right (R.B.child_ne hi)]
  exact h.label _ R.B.root (R.B.child_ne h.child).symm _ (R.B.bound i hi)

theorem valid (hd : d.Valid R.B) (hn : d.ring ≠ y) : d.Valid S.B :=
  ⟨⟨h.rings ▸ hd.1.1,by rw [← h.size _ hd.1.1 hn]; exact hd.1.2.1,hd.1.2.2.1,
      by rw [← h.ids]; exact hd.1.2.2.2⟩,hd.2⟩

theorem outside {x : ℕ} (hx : R.Outside y x) : S.Outside y x := by
  rcases hx with rfl|hb|⟨i,hi,hn,k,hk,rfl⟩
  · exact S.outside_zero _
  · exact .inr (.inl (h.joints ▸ hb))
  · rw [h.label _ hi hn _ hk]
    exact S.outside_pos _ (h.rings ▸ hi) hn (by rwa [← h.size i hi hn])

theorem rest (ht : R.Rest y U d b f) : S.Rest y U d b f := by
  refine ⟨ht.wires,?_,?_⟩
  · intro i hi hn
    have hm : i ∈ R.B.rings := h.rings.symm ▸ hi
    rw [← h.parent hm,← h.label i hm hn 0 (R.B.zero_lt hm)]
    exact ht.links i hm hn
  · intro i hi hn
    have hm : i ∈ R.B.rings := h.rings.symm ▸ hi
    rw [← h.size i hm hn]
    intro u v huv hv hw
    rw [← h.label _ hm hn _ (lt_trans huv hv),← h.label _ hm hn _ hv]
    exact ht.ring i hm hn u v huv hv hw

theorem reduced (hr : R.Reduced y U E d b) : S.Reduced y U E d b :=
  fun f ht he x hx => hr f (h.symm.rest ht) he x (h.symm.outside hx)

theorem replace {V : Pairing.Wiring} (sp : R.Split y U W) (sq : S.Split y U V)
    (hp : R.Passive y W E) (hq : S.Passive y V E) (hn : d.ring ≠ y) :
    R.Accept d b ↔ S.Accept d b := by
  rw [sp.reduce hp hn,sq.reduce hq hn]
  exact ⟨h.reduced,h.symm.reduced⟩

end Frame

/-- Putting y last in the enumeration preserves every earlier physical
label, independently of its new length. There is no order restriction on
the actual attachment positions around the root. -/
theorem last_frame {S : Raw} {L : List ℕ}
    (h₁ : R.B.children = L ++ [y]) (h₂ : S.B.children = L ++ [y])
    (hs : ∀ i ∈ 0 :: L, R.B.size i = S.B.size i) (hb : R.bridges = S.bridges) :
    R.Frame S y := by
  have hy : y ∈ R.B.children := by simp [h₁]
  have hm (i : ℕ) (hi : i ∈ R.B.rings) (hn : i ≠ y) : i ∈ 0 :: L := by
    simp [Board.rings,h₁,hn] at hi
    simpa using hi
  refine ⟨hy,h₁.trans h₂.symm,fun i hi hn => hs i (hm i hi hn),?_,hb⟩
  intro i hi hn k hk
  let slots (A : Raw) (j : ℕ) := (List.range (A.B.size j)).map fun u => (j,u)
  have he : (0 :: L).flatMap (slots R) = (0 :: L).flatMap (slots S) := by
    apply List.flatMap_congr
    intro j hj; simp [slots,hs j hj]
  have hin : (i,k) ∈ (0 :: L).flatMap (slots R) :=
    List.mem_flatMap.mpr ⟨i,hm i hi hn,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
  have ha (A : Raw) (hl : A.B.children = L ++ [y]) :
      A.shape.slots = (0 :: L).flatMap (slots A) ++ [y].flatMap (slots A) := by
    rw [← List.flatMap_append]
    change (0 :: A.B.children).flatMap (slots A) = _
    rw [hl]; rfl
  unfold Board.pos
  change 2 * (R.shape.slots.idxOf (i,k)+1) = 2 * (S.shape.slots.idxOf (i,k)+1)
  rw [ha R h₁,ha S h₂,← he,List.idxOf_append_of_mem hin,List.idxOf_append_of_mem hin]

end SmithOdd.Hub.Raw
