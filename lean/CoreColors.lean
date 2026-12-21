import PathNatural

/-! A coloring of the opened and chorded board can be checked one row
at a time. The proof for arbitrary codes includes omitted chords. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Undirected Network Cslib.Complexity
variable (F : Frame)

def row (u : Color ℕ) (i k : ℕ) := u (F.B.pos i k)
def path (u : Color ℕ) (k : ℕ) := if k = 0 then u 0 else F.row u 0 (k-1)

@[simp] theorem path_zero (u : Color ℕ) : F.path u 0 = u 0 := rfl
@[simp] theorem path_succ (u : Color ℕ) (i : ℕ) : F.path u (i+1) = F.row u 0 i := by
  simp [path]

def Round (i : ℕ) (c : Bool) (m : ℕ → Bool) (h : Color ℕ) :=
  (∀ k < F.B.size i, m k = false → h k = h (F.B.next i k)) ∧
  (c = false → h 11 = h 17)

def Rows (t : Marks) (c : ℕ → Bool) (u : Color ℕ) :=
  (∀ i ∈ F.B.rings, t.link i = false → u (F.B.parent i) = F.row u i 0) ∧
  (∀ k, k+1 < F.B.size 0 → t.bit 0 k = false → F.row u 0 k = F.row u 0 (k+1)) ∧
  ∀ i ∈ F.B.children, F.Round i (c i) (t.bit i) (F.row u i)

variable {F} {u : Color ℕ} {m : ℕ → ℕ → Prop} {t : Marks} {c : ℕ → Bool}
theorem oriented (symm : ∀ {x y}, m x y → m y x) :
    F.kept m u ↔ ∀ x y, (x,y) ∈ F.core.edges → ¬m x y → u x = u y := by
  constructor
  · intro h x y he hn
    obtain ⟨hx,hy⟩ := F.endpoints he
    by_cases eq : x = y
    · rw [eq]
    exact h x hx y hy (Graph.toSimpleGraph_adj.mpr ⟨eq,.inl he⟩) hn
  · intro h x _ y _ he hn
    rcases (Graph.toSimpleGraph_adj.mp he).2 with hl|hr
    · exact h x y hl hn
    · exact (h y x hr (fun e => hn (symm e))).symm

structure Record (F : Frame) (m : ℕ → ℕ → Prop) (t : Marks) (c : ℕ → Bool) : Prop where
  symm : ∀ {x y}, m x y → m y x
  horiz : ∀ i ∈ F.B.rings, ∀ k < F.B.size i,
    m (F.B.pos i k) (F.B.pos i (F.B.next i k)) ↔ t.bit i k = true
  vert : ∀ i ∈ F.B.rings, m (F.B.parent i) (F.B.pos i 0) ↔ t.link i = true
  chord : ∀ i ∈ F.B.children, m (F.B.pos i 11) (F.B.pos i 17) ↔ c i = true

theorem kept_rows (ht : F.Record m t c) : F.kept m u ↔ F.Rows t c u := by
  rw [oriented ht.symm]
  constructor
  · intro h
    refine ⟨?_,?_,fun i hi => ⟨?_,?_⟩⟩
    · intro i hi hb
      apply h _ _ ((F.edge ..).mpr (.inl ⟨(F.B.has_edge ..).mpr (.inr ⟨i,hi,rfl,rfl⟩),?_⟩))
      · rw [ht.vert i hi,hb]; decide
      intro he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      have hh := ((F.B.pos_eq hi (F.B.zero_lt hi) F.B.root (F.B.zero_lt F.B.root)).mp h2).1
      subst i
      exact F.B.pos_ne _ _ h1.symm
    · intro k hk hb
      have hk' : k < F.B.size 0 := by omega
      have he : F.B.next 0 k = k+1 := by simp [Board.next,hk.ne]
      rw [← he]
      apply h _ _ ((F.edge ..).mpr (.inl ⟨(F.B.has_edge ..).mpr
        (.inl ⟨0,F.B.root,k,hk',rfl,rfl⟩),?_⟩))
      · rw [ht.horiz _ F.B.root _ hk',hb]; decide
      intro e
      have hr := ((F.B.pos_eq F.B.root hk' F.B.root F.end_lt).mp (Prod.mk.inj e).1).2
      unfold endSlot at hr
      omega
    · intro k hk hb
      apply h _ _ ((F.edge ..).mpr (.inl ⟨(F.B.has_edge ..).mpr
        (.inl ⟨i,F.B.child hi,k,hk,rfl,rfl⟩),?_⟩))
      · rw [ht.horiz _ (F.B.child hi) _ hk,hb]; decide
      intro e
      exact F.B.child_ne hi (((F.B.pos_eq (F.B.child hi) hk F.B.root F.end_lt).mp
        (Prod.mk.inj e).1).1)
    · intro hb
      apply h _ _ ((F.edge ..).mpr (.inr ⟨i,hi,rfl,rfl⟩))
      rw [ht.chord _ hi,hb]; decide
  · rintro ⟨hv,hr,hc⟩ x y he hn
    rcases (F.edge ..).mp he with ⟨he,hs⟩|⟨i,hi,rfl,rfl⟩
    · rcases (F.B.has_edge ..).mp he with ⟨i,hi,k,hk,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
      · have hb := Bool.eq_false_iff.mpr (hn ∘ (ht.horiz i hi k hk).mpr)
        rcases F.B.mem_rings.mp hi with rfl|hi'
        · by_cases hl : k+1 = F.B.size 0
          · have he : k = F.endSlot := by unfold endSlot; omega
            exact (hs (by simp [Board.next,hl,first,last,← he])).elim
          rw [Board.next,ite_eq_right hl]
          exact hr k (by omega) hb
        · exact (hc i hi').1 k hk hb
      · exact hv i hi (Bool.eq_false_iff.mpr (hn ∘ (ht.vert i hi).mpr))
    · exact (hc i hi).2 (Bool.eq_false_iff.mpr (hn ∘ (ht.chord i hi).mpr))

theorem read_rows (F : Frame) (d : Code) (u : Color ℕ) : F.kept (state d).missing u ↔
    F.Rows (F.B.read d) (F.chordBit d) u := by
  apply kept_rows
  exact ⟨fun h => SimpleGraph.Adj.symm (G := (Graph.mk [] d.2).toSimpleGraph) h,
    fun _ _ _ _ => (Graph.adjBool_eq_true_iff _ _ _).symm,
    fun _ _ => (Graph.adjBool_eq_true_iff _ _ _).symm,fun i _ => (F.chordBit_iff d i).symm⟩

theorem write_rows (F : Frame) (a : ℕ) (v : Move) (b : ℕ → Bool) (u : Color ℕ) :
    F.kept (state (F.write a v b)).missing u ↔ F.Rows (v.marks b) (fun _ => false) u := by
  have ht := F.B.records_write (v.label F.B) (v.marks b)
  apply kept_rows
  exact ⟨ht.symm,ht.horiz,ht.vert,fun _ hi => iff_of_false (F.no_chord hi ∘ ht.internal)
    Bool.false_ne_true⟩

end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.read_rows
#print axioms SmithOdd.Short.Geometry.Frame.write_rows
