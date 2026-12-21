module
public import SmithOdd.SelectorInterval
public import SmithOdd.ScriptPlan

/-! Append a 38-contact selector to an ordinary 24-contact grid.
It is last in space and can be used at any point in the event list. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open Grid (consecutive shift present)

def count (N : ℕ) := 2 + 12*N + 19
def width (N : ℕ) := 2 * count N
def initial (N : ℕ) := consecutive (count N)
def domain (N i : ℕ) := i ≤ N
def address (N i : ℕ) : Wire := if i = N then (Grid.left N,Grid.left N+38) else Grid.address i
def routes (N : ℕ) (A : ArraySpec) (i : ℕ) :=
  if i = N then SelectorBlock.Interval.relocate (Grid.left N) SelectorBlock.routes else Block.table A i

variable {N i j : ℕ} {A : ArraySpec}

theorem initial_matches (N : ℕ) : Matches (width N) (initial N) := by
  rw [Matches,initial,Grid.ends_consecutive]; exact List.Perm.refl _

theorem big (N : ℕ) : 1 < Grid.left N := by unfold Grid.left; omega

theorem stores {i m : ℕ} (h : 1+12*i+m ≤ count N) :
    Stores (initial N) (Grid.left i) (rename (shift (Grid.left i)) (consecutive m)) := by
  have he (k : ℕ) : localName (Grid.left i) (shift (Grid.left i) k) = Grid.left i+k := by
    unfold localName shift
    split_ifs <;> omega
  intro x hx
  obtain ⟨e,he'⟩ : ∃ e ∈ rename (shift (Grid.left i)) (consecutive m),
      e = (x,partner x (rename (shift (Grid.left i)) (consecutive m))) ∨
      e = (partner x (rename (shift (Grid.left i)) (consecutive m)),x) := by
    rcases partner_mem hx with hm|hm
    · exact ⟨_,hm,.inl rfl⟩
    · exact ⟨_,hm,.inr rfl⟩
  obtain ⟨he',hor⟩ := he'
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp he'
  obtain ⟨k,hk,heq⟩ := List.mem_map.mp hab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have hlen := List.mem_range.mp hk
  have hmem : (localName (Grid.left i) (shift (Grid.left i) (2*k)),
      localName (Grid.left i) (shift (Grid.left i) (2*k+1))) ∈ initial N := by
    rw [he,he]
    have hn := present (by omega : 1+12*i+k < count N)
    unfold Grid.left initial
    convert hn using 1
    congr 1 <;> omega
  apply partner_of_mem (initial_matches N).nodup
  rcases hor with hx|hx <;> obtain ⟨h1,h2⟩ := Prod.mk.inj hx
  · rw [← h2,← h1]; exact .inl hmem
  · rw [← h1,← h2]; exact .inr hmem


theorem regions (hi : domain N i) :
    Region (width N) (address N i).1 (address N i).2 (base (routes N A i)) := by
  by_cases he : i = N
  · subst i
    rw [address,routes,ite_eq_left rfl,ite_eq_left rfl]
    exact SelectorBlock.Interval.region (n := width N) SelectorBlock.Interval.initial_matches (by decide) (big N)
      (by unfold width count Grid.left; omega)
  have h := (Block.starts N A).region (show i < N by unfold domain at hi; omega)
  rw [address,routes,ite_eq_right he,ite_eq_right he]
  exact {h with bound := by change Grid.left i + 24 < _; unfold width count Grid.left; unfold domain at hi; omega}

theorem stored (hi : domain N i) :
    Stores (initial N) (address N i).1 (base (routes N A i)) := by
  by_cases he : i = N
  · subst i
    rw [address,routes,ite_eq_left rfl,ite_eq_left rfl]
    exact stores (i := N) (m := 19) (by unfold count; omega)
  have hl : i < N := by unfold domain at hi; omega
  have h := Block.starts N A
  rw [address,routes,ite_eq_right he,ite_eq_right he]
  have hs : Stores (initial N) (Grid.left i) (rename (shift (Grid.left i)) Tile.pairs) :=
    stores (i := i) (m := 12) (by unfold count; omega)
  exact hs.replace (h i hl).2
    ((h i hl).2.ends_perm (Grid.raw_region hl).sparse (h i hl).1) (fun _ _ => rfl)

theorem apart (hi : domain N i) (hj : domain N j) (hij : i ≠ j) :
    (address N i).2 ≤ (address N j).1 ∨ (address N j).2 ≤ (address N i).1 := by
  unfold domain at hi hj
  simp only [address,Grid.address,Grid.left]
  split_ifs <;> simp only <;> omega

theorem ready (N : ℕ) (A : ArraySpec) :
    Ready (width N) (domain N) (address N) (rest (routes N A)) (initial N) := by
  refine ⟨initial_matches N,?_,fun _ => regions,fun _ => stored,?_⟩
  · exact partner_of_mem (initial_matches N).nodup (.inl
      (present (i := 0) (by unfold count; omega : 0 < count N)))
  intro i j hi hj hij k h1 h2
  have h := (regions (A := A) hi).occupy.mp h1
  have h' := (regions (A := A) hj).occupy.mp h2
  have := apart hi hj hij
  omega

structure Inputs where
  a : ℕ
  t : ℕ
  x : ℕ
  y : ℕ

def extra (N : ℕ) (I : Inputs) (v : Setting) :=
  rename (far (Grid.left N) 38) (SelectorBlock.data (v I.a) (v I.t) (v I.x) (v I.y))

def bank (N : ℕ) (A : ArraySpec) (I : Inputs) (v : Setting) (i : ℕ) :=
  if i = N then extra N I v else Grid.data (rows A) v i

def test (N : ℕ) (A : ArraySpec) (I : Inputs) (v : Setting) :=
  judge (address N) (bank N A I v)

theorem line (N : ℕ) (A : ArraySpec) (I : Inputs) (v : Setting) :
    Line (width N) (domain N) (address N) (bank N A I v) := by
  refine ⟨by unfold width count; omega,?_,?_,?_,?_,fun _ _ => apart,?_⟩
  · intro i hi
    unfold domain at hi
    simp only [address,Grid.address,Grid.left,width,count]
    split <;> simp only <;> omega
  · intro k hk hn
    by_cases h : k < Grid.left N
    · have he : (k-2)/24 < N := by unfold Grid.left at h; omega
      refine ⟨(k-2)/24,he.le,?_⟩
      simp only [address,ite_eq_right he.ne,Grid.address,Grid.left]; omega
    refine ⟨N,le_rfl,?_⟩
    rw [address,ite_eq_left rfl]
    simp only [width,count,Grid.left] at h hn ⊢; omega
  · intro i hi
    unfold domain at hi
    cases i with
    | zero => left; cases N <;> rfl
    | succ i =>
      refine .inr ⟨i,by unfold domain; omega,?_⟩
      simp only [address,ite_eq_right (show i ≠ N by omega),Grid.address,Grid.left]
      split <;> simp only <;> omega
  · right; exact ⟨N,le_rfl,by simp [address,width,count,Grid.left]; omega⟩
  intro i hi
  by_cases he : i = N
  · subst i
    rw [address,bank,ite_eq_left rfl,ite_eq_left rfl]
    exact SelectorBlock.Interval.data_ends (matching_sound
      (SelectorBlock.centers (v I.a) (v I.t) (v I.x) (v I.y)).1) (by decide) _
  rw [address,bank,ite_eq_right he,ite_eq_right he]
  exact (Grid.line N (rows A) v).data i (lt_of_le_of_ne hi he)

theorem ordinary (hi : i < N) : routes N A i = Block.table A i := ite_eq_right hi.ne
theorem last (N : ℕ) (A : ArraySpec) :
    routes N A N = SelectorBlock.Interval.relocate (Grid.left N) SelectorBlock.routes :=
  ite_eq_left rfl

theorem good (N : ℕ) (A : ArraySpec) (i : ℕ) : Good (routes N A i) := by
  unfold routes
  split
  · exact SelectorBlock.Interval.good_at SelectorBlock.good _
  exact Block.good _ _

variable {I : Inputs} {v : Setting}

theorem ordinary_test (hi : i < N) : test N A I v i = judgeAt A v i := by
  simp only [test,judge,bank,address,ite_eq_right hi.ne]; rfl

theorem last_test (N : ℕ) (A : ArraySpec) (I : Inputs) (v : Setting) : test N A I v N =
    SelectorBlock.Interval.testAt (Grid.left N) (v I.a) (v I.t) (v I.x) (v I.y) := by
  simp only [test,judge,bank,address]; rfl

theorem sound (N : ℕ) (A : ArraySpec) (I : Inputs) (v : Setting) :
    Sound (domain N) (routes N A) (test N A I v) := by
  have h := SelectorBlock.Interval.placed_sound (big N) (v I.a) (v I.t) (v I.x) (v I.y)
  constructor
  · intro i _ U V hu hv he
    simp only [test,judge,through,he.color_iff hu hv]
  · intro i hi
    rcases (show i ≤ N from hi).eq_or_lt with rfl|hl
    · rw [last_test,last]; exact h.rest 0 trivial
    rw [ordinary_test hl,ordinary hl]; exact (Block.sound N A v).rest i hl
  intro i hi b
  rcases (show i ≤ N from hi).eq_or_lt with rfl|hl
  · rw [last_test,last]; exact h.preserve 0 trivial b
  rw [ordinary_test hl,ordinary hl]; exact (Block.sound N A v).preserve i hl b

end SmithOdd.Undirected.MixedGrid
