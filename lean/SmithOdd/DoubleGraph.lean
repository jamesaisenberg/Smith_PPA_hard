module

public import SmithOdd.Cut

/-!
# Removing the marked edge

Copy a vertex x as 2x and 2x+1. Delete the marked pair in both copies,
then connect each marked endpoint to its twin.
-/

@[expose] public section

namespace SmithOdd.Double

open Cslib.Complexity

def tag (i : Bool) (a : ℕ) := 2 * a + i.toNat
def base (x : ℕ) := x / 2
def color (x : ℕ) := decide (x % 2 = 1)
def keep (i : Bool) (x : ℕ) := decide (color x = i)

@[simp] theorem base_tag (i : Bool) (a : ℕ) : base (tag i a) = a := by
  cases i <;> simp [base, tag]
  omega

@[simp] theorem color_tag (i : Bool) (a : ℕ) : color (tag i a) = i := by
  cases i <;> simp [color, tag]

@[simp] theorem keep_tag (i j : Bool) (a : ℕ) : keep i (tag j a) = decide (j = i) := by
  simp [keep]

@[simp] theorem tag_base (x : ℕ) : tag (color x) (base x) = x := by
  unfold tag color base
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

@[simp] theorem tag_eq {i j : Bool} {a b : ℕ} :
    tag i a = tag j b ↔ i = j ∧ a = b :=
  ⟨fun h => ⟨by simpa using congrArg color h, by simpa using congrArg base h⟩,
   by rintro ⟨rfl,rfl⟩; rfl⟩

theorem tag_inj (i : Bool) : Function.Injective (tag i) :=
  fun _ _ h => (tag_eq.mp h).2

theorem tag_cases (x : ℕ) : ∃ i a, x = tag i a :=
  ⟨color x, base x, (tag_base x).symm⟩

/-- A marked graph with both endpoints declared and adjacent. -/
structure Marked where
  graph : Graph
  u : ℕ
  v : ℕ
  hu : u ∈ graph.vertices
  hv : v ∈ graph.vertices
  hmark : graph.toSimpleGraph.Adj u v

namespace Marked

variable (M : Marked)

def mark := s(M.u, M.v)
def endpoint (x : ℕ) : Prop := x = M.u ∨ x = M.v

def unmarked (e : ℕ × ℕ) : Bool :=
  decide (s(e.1,e.2) ≠ M.mark)

def inside (i : Bool) :=
  (M.graph.edges.filter M.unmarked).map (Prod.map (tag i) (tag i))

def doubled : Graph :=
  ⟨M.graph.vertices.map (tag false) ++ M.graph.vertices.map (tag true),
   (tag false M.u, tag true M.u) :: (tag false M.v, tag true M.v) ::
   (M.inside false ++ M.inside true)⟩

@[simp] theorem tag_mem (i : Bool) (x : ℕ) :
    tag i x ∈ M.doubled.vertices ↔ x ∈ M.graph.vertices := by
  cases i <;> simp [doubled]

theorem base_mem {x : ℕ} (hx : x ∈ M.doubled.vertices) : base x ∈ M.graph.vertices :=
  (M.tag_mem (color x) _).mp (by simpa using hx)

private theorem inside_mem (k i j : Bool) (x y : ℕ) :
    (tag i x, tag j y) ∈ M.inside k ↔
    k = i ∧ k = j ∧ (x,y) ∈ M.graph.edges ∧ s(x,y) ≠ M.mark := by
  simp only [inside, List.mem_map, List.mem_filter, unmarked, decide_eq_true_eq,
    Prod.exists, Prod.map_apply, Prod.mk.injEq, tag_eq]
  constructor
  · rintro ⟨a,b,⟨hm,hn⟩,⟨hi,rfl⟩,hj,rfl⟩
    exact ⟨hi,hj,hm,hn⟩
  · rintro ⟨hi,hj,hm,hn⟩
    exact ⟨x,y,⟨hm,hn⟩,⟨hi,rfl⟩,hj,rfl⟩

theorem same_adj (i : Bool) (x y : ℕ) :
    M.doubled.toSimpleGraph.Adj (tag i x) (tag i y) ↔
      M.graph.toSimpleGraph.Adj x y ∧ s(x,y) ≠ M.mark := by
  have hcomm : s(y,x) = s(x,y) := Sym2.eq_swap
  rw [Graph.toSimpleGraph_adj,Graph.toSimpleGraph_adj]
  cases i <;> simp [doubled, inside_mem, hcomm] <;> tauto

theorem cross_adj (i : Bool) (x y : ℕ) :
    M.doubled.toSimpleGraph.Adj (tag i x) (tag (!i) y) ↔
      y = x ∧ M.endpoint x := by
  rw [Graph.toSimpleGraph_adj]
  cases i <;> simp [doubled, inside_mem, endpoint] <;> grind

theorem crosses {i : Bool} {x y : ℕ} (hx : keep i x = true) (hy : keep i y = false)
    (h : M.doubled.toSimpleGraph.Adj x y) :
    y = tag (!i) (base x) ∧ (x = tag i M.u ∨ x = tag i M.v) := by
  obtain ⟨a,b,rfl⟩ := tag_cases x
  obtain ⟨c,d,rfl⟩ := tag_cases y
  simp only [keep_tag, decide_eq_true_eq] at hx
  subst a
  have hc : c = !i := Bool.eq_not_of_ne (by simpa only [keep_tag, decide_eq_false_iff_not] using hy)
  subst c
  obtain ⟨rfl,he⟩ := (M.cross_adj i b d).mp h
  simpa only [endpoint, tag_eq, base_tag, true_and, and_true] using he

theorem enough (i : Bool) {p : List ℕ} (hp : IsTour M.doubled p)
    {q : List ℕ} (hq : IsTour M.graph q) : 3 ≤ (p.filter (keep i)).length := by
  have he : (p.filter (keep i)).Perm (q.map (tag i)) := by
    apply (List.perm_ext_iff_of_nodup (hp.1.filter _) (hq.1.map (tag_inj i))).mpr
    intro x
    obtain ⟨k,a,rfl⟩ := tag_cases x
    simp only [List.mem_filter, hp.2.1 _, tag_mem, keep_tag, decide_eq_true_eq,
      List.mem_map, tag_eq, hq.2.1 _]
    grind
  simpa only [he.length_eq,List.length_map] using (show 3 ≤ (q.map (tag i)).length from
    by simpa using hq.2.2.1)

/-- The assumptions required by the generic cut decoder hold on either side. -/
def side (i : Bool) {q : List ℕ} (hq : IsTour M.graph q) : Cut.Side M.doubled where
  keep := keep i
  u := tag i M.u
  v := tag i M.v
  cut _ _ hx hy h := (M.crosses hx hy h).2
  absent := fun h => ((M.same_adj _ _ _).mp h).2 rfl
  unique _ _ _ hx hy hz hab hac :=
    (M.crosses hx hy hab).1.trans (M.crosses hx hz hac).1.symm
  enough _ hp := M.enough i hp hq
  outside := ⟨tag (!i) M.u, (M.tag_mem _ _).mpr M.hu, by simp⟩

theorem cover {q : List ℕ} (hq : IsTour M.graph q) (a : ℕ) (_ : a ∈ M.doubled.vertices) :
    (M.side false hq).keep a = true ∨ (M.side true hq).keep a = true := by
  change keep false a = true ∨ keep true a = true
  simp only [keep, decide_eq_true_eq]
  cases color a <;> simp

/-- The old neighbor label is recovered by forgetting the color,
except at a crossing where the marked partner replaces the twin. -/
def partner (x : ℕ) := if x = M.u then M.v else M.u

theorem partner_eq {x y : ℕ} (h : s(x,y) = M.mark) :
    M.endpoint x ∧ y = M.partner x := by
  have hn := M.hmark.ne
  unfold endpoint partner
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> grind

theorem partner_adj {x : ℕ} (h : M.endpoint x) :
    M.graph.toSimpleGraph.Adj x (M.partner x) ∧ s(x,M.partner x) = M.mark ∧
    M.partner x ∈ M.graph.vertices := by
  have hn := M.hmark.ne
  rcases h with h|h <;> subst x
  · simpa only [partner,ite_true] using
      (show M.graph.toSimpleGraph.Adj M.u M.v ∧ s(M.u,M.v) = M.mark ∧ M.v ∈ M.graph.vertices from
        ⟨M.hmark,rfl,M.hv⟩)
  · simpa only [partner,ite_eq_right hn.symm] using
      (show M.graph.toSimpleGraph.Adj M.v M.u ∧ s(M.v,M.u) = M.mark ∧ M.u ∈ M.graph.vertices from
        ⟨M.hmark.symm,Sym2.eq_swap,M.hu⟩)

def liftNbr (i : Bool) (x y : ℕ) : ℕ :=
  if s(x,y) = M.mark then tag (!i) x else tag i y

theorem liftNbr_inj (i : Bool) (x : ℕ) : Function.Injective (M.liftNbr i x) := by
  intro y z he
  unfold liftNbr at he
  split at he <;> split at he
  · rename_i hy hz
    exact (M.partner_eq hy).2.trans (M.partner_eq hz).2.symm
  · simp at he
  · simp at he
  · exact (tag_eq.mp he).2

theorem liftNbr_ok {x y : ℕ} (i : Bool) (hx : x ∈ M.graph.vertices)
    (hy : y ∈ M.graph.vertices) (h : M.graph.toSimpleGraph.Adj x y) :
    M.liftNbr i x y ∈ M.doubled.vertices ∧
    M.doubled.toSimpleGraph.Adj (tag i x) (M.liftNbr i x y) := by
  unfold liftNbr
  split
  · rename_i he
    exact ⟨(M.tag_mem _ _).mpr hx, (M.cross_adj _ _ _).mpr ⟨rfl,(M.partner_eq he).1⟩⟩
  · rename_i he
    exact ⟨(M.tag_mem _ _).mpr hy, (M.same_adj _ _ _).mpr ⟨h,he⟩⟩

theorem liftNbr_onto {x z : ℕ} (i : Bool) (hz : z ∈ M.doubled.vertices)
    (h : M.doubled.toSimpleGraph.Adj (tag i x) z) :
    ∃ y ∈ M.graph.vertices, M.graph.toSimpleGraph.Adj x y ∧ M.liftNbr i x y = z := by
  obtain ⟨j,y,rfl⟩ := tag_cases z
  by_cases hj : j = i
  · subst j
    obtain ⟨hxy,he⟩ := (M.same_adj _ _ _).mp h
    exact ⟨y, (M.tag_mem _ _).mp hz, hxy, by simp [liftNbr,he]⟩
  · have heq := Bool.eq_not_of_ne hj
    subst j
    obtain ⟨he,hend⟩ := (M.cross_adj _ _ _).mp h
    subst y
    obtain ⟨hadj,hm,hmem⟩ := M.partner_adj hend
    exact ⟨_,hmem,hadj,by simp [liftNbr,hm]⟩

theorem degree_tag {x : ℕ} (hx : x ∈ M.graph.vertices) (i : Bool) :
    M.doubled.induced.degree ⟨tag i x, (M.tag_mem i x).mpr hx⟩ =
      M.graph.induced.degree ⟨x,hx⟩ := by
  let a : {v // v ∈ M.graph.vertices} := ⟨x,hx⟩
  let b : {v // v ∈ M.doubled.vertices} := ⟨tag i x,(M.tag_mem i x).mpr hx⟩
  let f : M.graph.induced.neighborSet a → M.doubled.induced.neighborSet b :=
    fun y =>
      let h := M.liftNbr_ok i hx y.val.property y.property
      ⟨⟨_,h.1⟩,h.2⟩
  have hb : Function.Bijective f := by
    constructor
    · intro y z he
      apply Subtype.ext
      apply Subtype.ext
      exact M.liftNbr_inj i x (congrArg (fun w => w.val.val) he)
    · intro z
      obtain ⟨y,hy,hxy,heq⟩ := M.liftNbr_onto i z.val.property z.property
      exact ⟨⟨⟨y,hy⟩,hxy⟩,Subtype.ext (Subtype.ext heq)⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (Equiv.ofBijective f hb)).symm

theorem odd (h : AllOdd M.graph) : AllOdd M.doubled := by
  rintro ⟨v,hv⟩
  obtain ⟨i,x,rfl⟩ := tag_cases v
  have hx := (M.tag_mem i x).mp hv
  rw [M.degree_tag hx i]
  exact h ⟨x,hx⟩

end Marked
end SmithOdd.Double
