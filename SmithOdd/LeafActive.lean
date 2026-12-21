module
public import SmithOdd.LeafPassive

/-! Gluing a physical active-row coloring to the rest of the board.
Terminal zero is now the hub. Cycle position zero has no entry edge,
and only the wire at the hole is redirected. -/
@[expose] public section
namespace SmithOdd.Hub.Site
open Network Pairing

variable {D : Scheme} {C : ChordRing} (A : Site D C)

def marks (j : ℕ) (c : Bool) (b : ℕ → Bool) :=
  if c then Seal.extraMarks A.y C.l j b else (Move.mk A.y j).marks b

def wiring (c : Bool) :=
  if c then A.raw.openAt (A.raw.B.pos A.y C.l) else A.raw.wires ++ A.raw.bridges

def test (j : ℕ) (c : Bool) (b : ℕ → Bool) :=
  A.raw.Test (A.wiring c) (A.raw.B.pos A.y j) (A.marks j c b)

/-- The physical exterior is independent of the position of the hole
and of the decision to omit the chord. -/
structure Exterior (b : ℕ → Bool) (f : Color ℕ) : Prop where
  wires : Respects (A.U ++ D.build.bridges) f
  horiz : ∀ i ∈ A.raw.B.rings, i ≠ A.y → ∀ k < A.raw.B.size i,
    Move.bits (if i = 0 then A.y else 0) (b i) k = false →
    f (A.raw.B.pos i k) = f (A.raw.B.pos i (A.raw.B.next i k))
  vert : ∀ i ∈ A.raw.B.rings, i ≠ A.y → i ≠ 0 →
    f (A.raw.B.parent i) = f (A.raw.B.pos i 0)

def Binds (f h : Color ℕ) :=
  f 0 = h 0 ∧ ∀ i ∈ positive C.r, f (A.pin i) = h i

variable {j : ℕ} {c : Bool} {m b : ℕ → Bool} {g f h : Color ℕ}

theorem keep (he : ChordParity.Exit C.n C.l (C.l+6) j c m)
    (hf : A.Exterior b f) (hh : Respects (C.physical j c m) h)
    (hg : ∀ x, A.raw.Outside A.y x → g x = f x)
    (hi : ∀ i < C.n, g (A.raw.B.pos A.y i) = h (C.r+i)) :
    Seal.Kept A.raw.B (A.marks j c b) g := by
  have hbit (k : ℕ) (hk : k < C.n) : (A.marks j c b).bit A.y k = m k := by
    rw [ChordParity.active_iff C.parity] at he
    cases c
    · have hn : j ≠ 0 := by have := he.1; omega
      simpa [marks,Move.marks,Move.atRing,Move.bits,hn] using (he.2.2.2.2.2 k hk).symm
    · simpa [marks,Seal.extraMarks] using (he.2.2.2 k hk).symm
  have hav := A.raw.B.child_ne A.child
  constructor
  · intro i hri k hk hb
    by_cases hy : i = A.y
    · subst i
      rw [A.len] at hk
      rw [hbit k hk] at hb
      have hh' := (C.cycle_iff m h).mp (respects_append.mp (respects_append.mp hh).1).1 k hk hb
      have hn := A.raw.B.next_lt (A.len.symm ▸ hk : k < A.raw.B.size A.y)
      rw [A.len] at hn
      rw [hi _ hk,hi _ hn,Board.next,A.len]; exact hh'
    rw [hg _ (A.raw.outside_pos _ hri hy hk),
      hg _ (A.raw.outside_pos _ hri hy (A.raw.B.next_lt hk))]
    apply hf.horiz _ hri hy _ hk
    cases c <;> simpa [marks,Seal.extraMarks,Move.marks,Move.atRing,hy] using hb
  · intro i hri hb
    have hn : (Move.mk A.y j).atRing i = 0 := by
      cases c <;> simpa [marks,Seal.extraMarks,Move.marks] using hb
    have hy : i ≠ A.y := by
      rintro rfl; simp [Move.atRing,he.1.ne'] at hn
    have hz : i ≠ 0 := by
      rintro rfl; simp [Move.atRing,hav.symm,hav] at hn
    rw [hg _ (A.raw.outside_parent _ _ hri A.child),
      hg _ (A.raw.outside_pos _ hri hy (A.raw.B.zero_lt hri))]
    exact hf.vert _ hri hy hz

theorem reroute (he : ChordParity.Exit C.n C.l (C.l+6) j c m)
    (hb : A.Binds f h) (hg : ∀ x, A.raw.Outside A.y x → g x = f x)
    (hi : ∀ i < C.n, g (A.raw.B.pos A.y i) = h (C.r+i))
    (u : ℕ) (hu : u ∈ ends C.legs) :
    (g ∘ Paired.endAt (A.raw.B.pos A.y j) ∘ A.label) u = (h ∘ C.redirect j) u := by
  have hj := he.2.1
  have hz := hg _ (A.raw.outside_zero _)
  rcases List.mem_append.mp (C.cover.mem_iff.mp hu) with ht|hp
  · have ht' := (positive_mem.mp ht).2
    have hx := A.outside ht'
    have hn := A.raw.outside_ne _ A.child hx (A.len.symm ▸ hj)
    simp [Function.comp,Paired.endAt,A.socket ht',hn,hg _ hx,hb.2 u ht,ChordRing.redirect,
      show u ≠ C.r+j by omega]
  · obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hp
    have hl := (positive_mem.mp hi').2
    have hp' : A.shape.board.pos A.y i = A.raw.B.pos A.y j ↔ i = j := by
      rw [show A.shape.board.pos A.y i = A.raw.B.pos A.y i from rfl,
        A.raw.B.pos_eq (A.raw.B.child A.child) (A.len.symm ▸ hl)
          (A.raw.B.child A.child) (A.len.symm ▸ hj)]
      simp
    by_cases hn : i = j
    · subst i; simp [Function.comp,Paired.endAt,ChordRing.redirect,hp',hz,hb.1]
    · simp [Function.comp,Paired.endAt,ChordRing.redirect,hp',hn]; exact hi i hl

theorem connect (he : ChordParity.Exit C.n C.l (C.l+6) j c m)
    (hf : A.Exterior b f) (hh : Respects (C.physical j c m) h)
    (hb : A.Binds f h) (hg : ∀ x, A.raw.Outside A.y x → g x = f x)
    (hi : ∀ i < C.n, g (A.raw.B.pos A.y i) = h (C.r+i)) :
    Respects (A.wiring c) (g ∘ Paired.endAt (A.raw.B.pos A.y j)) := by
  let t := g ∘ Paired.endAt (A.raw.B.pos A.y j)
  have heq := A.reroute he hb hg hi
  have hw : Respects (A.U ++ D.build.bridges) t := by
    refine Raw.agree_on_ends hf.wires ?_
    intro x hx
    have ho := A.assembly.split.external x hx
    have hn := A.raw.outside_ne A.y A.child ho (A.len.symm ▸ he.2.1)
    simpa only [t,Function.comp_apply,Paired.endAt,ite_eq_right hn] using hg x ho
  have hm : Respects (Tape.rename A.label C.body) t := by
    rw [Tape.rename_respects]
    have hr := (respects_append.mp hh).2
    rw [ite_eq_right (by simp [he.1.ne']),Tape.rename_respects] at hr
    apply Raw.agree_on_ends hr
    intro i hi'
    exact heq i (by exact List.mem_append_right _ hi')
  have hall := respects_append.mpr ⟨hm,hw⟩
  rw [← List.append_assoc] at hall
  have ht : A.raw.wires = (A.raw.B.pos A.y C.l,A.raw.B.pos A.y (C.l+6)) ::
      (Tape.rename A.label C.body ++ A.U) := by
    change Tape.rename A.label ((C.r+C.l,C.r+(C.l+6))::C.body) ++ A.U = _
    simp only [Tape.rename,List.map_cons,A.loc,List.cons_append]; rfl
  cases c
  · have hl : A.raw.B.pos A.y C.l ≠ A.raw.B.pos A.y j :=
      fun e => he.2.2.1 ((A.raw.B.pos_eq (A.raw.B.child A.child)
        (A.len.symm ▸ lt_trans C.parity.ordered C.parity.inside) (A.raw.B.child A.child)
        (A.len.symm ▸ he.2.1)).mp e).2.symm
    have hr : A.raw.B.pos A.y (C.l+6) ≠ A.raw.B.pos A.y j :=
      fun e => he.2.2.2.1 ((A.raw.B.pos_eq (A.raw.B.child A.child)
        (A.len.symm ▸ C.parity.inside) (A.raw.B.child A.child) (A.len.symm ▸ he.2.1)).mp e).2.symm
    change Respects (A.raw.wires ++ D.build.bridges) t
    rw [ht,List.cons_append,respects_cons]
    refine ⟨?_,hall⟩
    simp only [t,Function.comp_apply,Paired.endAt,ite_eq_right hl,ite_eq_right hr,
      hi _ (lt_trans C.parity.ordered C.parity.inside),hi _ C.parity.inside]
    exact (respects_append.mp (respects_append.mp hh).1).2 C.chord List.mem_cons_self
  · change Respects (removeAt (A.raw.B.pos A.y C.l) A.raw.wires ++ D.build.bridges) t
    rw [ht,removeAt,List.filter_cons]
    simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false]
    intro e h; apply hall; rw [List.mem_append] at h ⊢
    exact h.imp_left (fun h => (List.mem_filter.mp h).1)

variable {d₀ : Move} {b₀ : ℕ → Bool}

/-- Constancy on the core implies constancy also at internal wire
junctions. In the open case both tips already have the same color. -/
theorem constant (init : A.raw.Accept d₀ b₀) (hj : j < C.n) (hc : Within A.raw.B.core.vertices g (g 0))
    (hw : Respects (A.wiring c) (g ∘ Paired.endAt (A.raw.B.pos A.y j))) :
    ∀ x, A.raw.Outside A.y x → g x = g 0 := by
  have he (x : ℕ) (hx : x ∈ A.raw.B.core.vertices) :
      (g ∘ Paired.endAt (A.raw.B.pos A.y j)) x = g 0 := by
    simp only [Function.comp_apply,Paired.endAt]; split
    · rfl
    · exact hc x hx
  have hfull : Respects (A.raw.wires ++ A.raw.bridges) (g ∘ Paired.endAt (A.raw.B.pos A.y j)) := by
    cases c
    · exact hw
    have h₁ : C.l < A.raw.B.size A.y := A.len.symm ▸ lt_trans C.parity.ordered C.parity.inside
    have h₂ : C.l+6 < A.raw.B.size A.y := A.len.symm ▸ C.parity.inside
    have hi := A.raw.B.child A.child
    have hne := A.raw.B.child_ne A.child
    have hl := C.parity.left
    have ha := (A.raw.B.pos_free hi h₁).mpr ⟨by omega,by tauto⟩
    have hb := (A.raw.B.pos_free hi h₂).mpr ⟨by omega,by tauto⟩
    exact ((Raw.opening ha hb A.wire).2.2.2 _).mpr
      ⟨(he _ (A.raw.B.free_core ha)).trans (he _ (A.raw.B.free_core hb)).symm,hw⟩
  intro x hx
  rcases hx with rfl|hb|⟨i,hi,_,k,hk,rfl⟩
  · rfl
  · have hn := A.raw.outside_ne A.y A.child (x := x) (.inr (.inl hb)) (A.len.symm ▸ hj)
    have ht := (A.raw.projects init).anchor _ _ hfull (fun i hi => he i (A.raw.B.free_core hi))
      x (by rw [ends_append]; exact List.mem_append_right _ hb)
    simpa [Paired.endAt,hn] using ht
  · exact hc _ (A.raw.B.pos_mem hi hk)

def Separated (f h : Color ℕ) :=
  (∃ x, A.raw.Outside A.y x ∧ f x ≠ f 0) ∨ (∃ i < C.n, h (C.r+i) ≠ f 0)

theorem reject (init : A.raw.Accept d₀ b₀) (he : ChordParity.Exit C.n C.l (C.l+6) j c m)
    (hf : A.Exterior b f) (hh : Respects (C.physical j c m) h)
    (hb : A.Binds f h) (hs : A.Separated f h) : ¬ A.test j c b := by
  intro ht
  obtain ⟨g,hg,hi⟩ := A.raw.fill _ A.child f (fun i => h (C.r+i))
  rw [A.len] at hi
  have hw := A.connect he hf hh hb hg hi
  have hc := ht g (A.keep he hf hh hg hi) hw
  have hz := hg 0 (A.raw.outside_zero _)
  rcases hs with ⟨x,hx,hne⟩|⟨i,hl,hne⟩
  · exact hne ((hg x hx).symm.trans ((A.constant init he.2.1 hc hw x hx).trans hz))
  · exact hne ((hi i hl).symm.trans ((hc _ (A.raw.B.pos_mem (A.raw.B.child A.child)
      (A.len.symm ▸ hl))).trans hz))

end SmithOdd.Hub.Site
