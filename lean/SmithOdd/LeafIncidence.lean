module
public import SmithOdd.LeafSelection

/-!
The middle relation for the undirected selector. The R table is explicit.
For L, prove that every color which passes the public test has exactly
one entry and that no other color has any entry. The indexing handles
one-way suggestions, duplicate suggestions and self-loops.
-/
@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity
variable {a : Input}

theorem adj_symm {u v : Name} (h : adj a u v = true) : adj a v u = true :=
  (undirectedEdge_comm ..).trans h

theorem rank_inj {u v w : Name} (hv : adj a u v = true) (hw : adj a u w = true)
    (hr : rank a u v = rank a u w) : v = w := by
  obtain h1|h2 := eq_or_eq_of_undirectedEdge hv <;>
    obtain k1|k2 := eq_or_eq_of_undirectedEdge hw
  · exact h1.trans k1.symm
  · subst v
    symm; simpa [rank,hv] using hr.symm
  · subst w
    simpa [rank,hw] using hr
  · exact h2.trans k2.symm

theorem rank_exists (u : Name) (x : Bool) :
    (∃ v, adj a u v = true ∧ rank a u v = x) ↔
      live a u ∧ (!oddAt a u || !x) = true := by
  have hslot : (∃ v, adj a u v = true ∧ rank a u v = x) ↔
      ((adj a u (fstN (a,u)) = true ∧ x = false) ∨
       (adj a u (sndN (a,u)) = true ∧ rank a u (sndN (a,u)) = x)) := by
    constructor
    · rintro ⟨v,h,he⟩
      rcases eq_or_eq_of_undirectedEdge h with rfl|rfl
      · exact Or.inl ⟨h,by simpa [rank] using he.symm⟩
      · exact Or.inr ⟨h,he⟩
    · rintro (⟨h,rfl⟩|⟨h,he⟩)
      · exact ⟨_,h,by simp [rank]⟩
      · exact ⟨_,h,he⟩
  have hl : live a u ↔
      (adj a u (fstN (a,u)) = true ∨ adj a u (sndN (a,u)) = true) := by
    constructor
    · rintro ⟨_,v,h⟩
      rcases eq_or_eq_of_undirectedEdge h with rfl|rfl <;> tauto
    · rintro (h|h) <;> exact ⟨adj_len (adj_symm h),_,h⟩
  rw [hslot,hl]
  unfold oddAt hasOddDegree rank adj
  by_cases h : sndN (a,u) = fstN (a,u)
  · rw [h]
    cases x <;> cases undirectedEdge fstN sndN a u (fstN (a,u)) <;> simp
  · cases x <;> cases undirectedEdge fstN sndN a u (fstN (a,u)) <;>
      cases undirectedEdge fstN sndN a u (sndN (a,u)) <;> simp [h]

inductive Right (a : Input) where
  | one (e : Edge a)
  | three (e : Edge a)
  | five (e : Edge a)
  | seven (e : Edge a)

def Right.color : Right a → Bool × Bool
  | .one e => (rank a e.lo e.hi, false)
  | .three e => (!rank a e.lo e.hi, false)
  | .five _ => (false, true)
  | .seven e => (rank a e.hi e.lo, false)

def Right.read (r : Right a) (c : Bool) : Left a :=
  match r with
  | .one e => if c then .two e else .original e.lo
  | .three e => if c then .two e else .four e
  | .five e => if c then .six e else .four e
  | .seven e => if c then .six e else .original e.hi

theorem right_color (r : Right a) (c : Bool) : (r.read c).color = c := by
  cases r <;> cases c <;> rfl

def Inc (l : Left a) (r : Right a) : Prop := r.read l.color = l

theorem right_inc (r : Right a) (c : Bool) (l : Left a) :
    l = r.read c ↔ Inc l r ∧ l.color = c := by
  unfold Inc
  constructor
  · rintro rfl
    simp [right_color]
  · rintro ⟨h,hc⟩
    rw [←hc,h]

def passes (l : Left a) (p : Bool × Bool) : Prop :=
  prior (Event.mk l p.1 p.2) ∧ clause (Event.mk l p.1 p.2) = true

theorem edge_eq {e f : Edge a} (hl : e.lo = f.lo) (hr : e.hi = f.hi) : e = f := by
  cases e; cases f; congr

theorem original_exists (u : Name) (p : Bool × Bool) :
    (∃ r : Right a, Inc (.original u) r ∧ r.color = p) ↔ passes (.original u : Left a) p := by
  rcases p with ⟨x,y⟩
  have hs : passes (.original u : Left a) (x,y) ↔
      (∃ v, adj a u v = true ∧ rank a u v = x) ∧ y = false := by
    rw [rank_exists]
    simp [passes,prior,clause,Left.ok,Left.colors,Left.leaf,select_eq,Pair.contains]
    tauto
  rw [hs]
  constructor
  · rintro ⟨r,h,hc⟩
    cases r with
    | one e =>
      simp [Inc,Left.color,Right.read] at h
      subst u
      exact ⟨⟨_,e.valid,(Prod.mk.inj hc).1⟩,(Prod.mk.inj hc).2.symm⟩
    | seven e =>
      simp [Inc,Left.color,Right.read] at h
      subst u
      exact ⟨⟨_,adj_symm e.valid,(Prod.mk.inj hc).1⟩,(Prod.mk.inj hc).2.symm⟩
    | _ => simp [Inc,Left.color,Right.read] at h
  · rintro ⟨⟨v,h,rfl⟩,rfl⟩
    rcases lt_trichotomy u v with hl|he|hg
    · exact ⟨.one ⟨u,v,hl,h⟩,rfl,rfl⟩
    · subst v; simp [adj] at h
    · exact ⟨.seven ⟨v,u,hg,adj_symm h⟩,rfl,rfl⟩


theorem original_unique (u : Name) (r s : Right a) (hr : Inc (.original u) r)
    (hs : Inc (.original u) s) (hc : r.color = s.color) : r = s := by
  cases r <;> cases s <;> simp [Inc, Left.color, Right.read, Right.color] at hr hs hc
  · rename_i e f
    subst u
    apply congrArg Right.one
    refine edge_eq hs.symm ?_
    have hf := f.valid
    rw [hs] at hf hc
    exact rank_inj e.valid hf hc
  · rename_i e f
    subst u
    have hf := adj_symm f.valid
    rw [hs] at hf hc
    have he := rank_inj e.valid hf hc
    have hlt := f.sorted
    rw [hs, ← he] at hlt
    exact (asymm e.sorted hlt).elim
  · rename_i e f
    subst u
    have hf := f.valid
    rw [hs] at hf hc
    have he := rank_inj (adj_symm e.valid) hf hc
    have hlt := f.sorted
    rw [hs, ← he] at hlt
    exact (asymm e.sorted hlt).elim
  · rename_i e f
    subst u
    apply congrArg Right.seven
    refine edge_eq ?_ hs.symm
    have hf := adj_symm f.valid
    rw [hs] at hf hc
    exact rank_inj (adj_symm e.valid) hf hc

theorem two_neighbors (e : Edge a) (r : Right a) :
    Inc (.two e) r ↔ r = .one e ∨ r = .three e := by
  cases r <;> simp [Inc,Left.color,Right.read]

theorem four_neighbors (e : Edge a) (r : Right a) :
    Inc (.four e) r ↔ r = .three e ∨ r = .five e := by
  cases r <;> simp [Inc,Left.color,Right.read]

theorem six_neighbors (e : Edge a) (r : Right a) :
    Inc (.six e) r ↔ r = .five e ∨ r = .seven e := by
  cases r <;> simp [Inc,Left.color,Right.read]

theorem left_exists (l : Left a) (p : Bool × Bool) :
    (∃ r, Inc l r ∧ r.color = p) ↔ passes l p := by
  cases l with
  | original u => exact original_exists u p
  | two e =>
    rcases p with ⟨x,y⟩
    simp [two_neighbors,or_and_right,exists_or,passes,prior,clause,Left.ok,Left.leaf,
      Left.colors,Right.color,select_eq,Pair.contains]
    cases rank a e.lo e.hi <;> cases x <;> cases y <;> decide
  | four e =>
    rcases p with ⟨x,y⟩
    simp [four_neighbors,or_and_right,exists_or,passes,prior,clause,Left.ok,Left.leaf,
      Left.colors,Right.color,select_eq]
    cases rank a e.lo e.hi <;> cases x <;> cases y <;> decide
  | six e =>
    rcases p with ⟨x,y⟩
    simp [six_neighbors,or_and_right,exists_or,passes,prior,clause,Left.ok,Left.leaf,
      Left.colors,Right.color,select_eq]
    cases rank a e.hi e.lo <;> cases x <;> cases y <;> decide

theorem left_unique (l : Left a) (r s : Right a)
    (hr : Inc l r) (hs : Inc l s) (hc : r.color = s.color) : r = s := by
  cases l with
  | original u => exact original_unique u r s hr hs hc
  | two e =>
    rw [two_neighbors] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> simp [Right.color] at *
  | four e =>
    rw [four_neighbors] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> simp [Right.color] at *
  | six e =>
    rw [six_neighbors] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> simp [Right.color] at *

theorem left_table (l : Left a) (p : Bool × Bool) :
    passes l p ↔ ∃! r, Inc l r ∧ r.color = p := by
  rw [← left_exists]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r,⟨hr,rfl⟩,fun s hs => left_unique l s r hs.1 hr hs.2⟩
  · exact ExistsUnique.exists

theorem right_table (r : Right a) (c : Bool) :
    ∃! l, Inc l r ∧ l.color = c :=
  ⟨_,(right_inc r c _).mp rfl,fun l h => (right_inc r c l).mpr h⟩

end SmithOdd.Undirected
