module
public import SmithOdd.LeafValidate

/-! The three controls for the selector and the two incidence tables.
Each entry only needs its promised value at an actual incidence. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity
variable {a : Input} {l : Left a} {r : Right a}

def flagA (a : Input) (s : Name) :=
  let w := activeL a s
  if tag a w = two then !rank a (lo a w) (hi a w)
  else if tag a w = three then rank a (hi a w) (lo a w)
  else true

def flagT (a : Input) (s : Name) :=
  let code := tag a (activeL a s)
  decide (code = two) || decide (code = three)

def leaf (a : Input) (s : Name) :=
  let w := activeL a s
  decide (tag a w = zero) && oddAt a (lo a w)

def forward (a : Input) (s : Name) (x y : Bool) :=
  let w := activeL a s
  let u := lo a w
  let v := hi a w
  let t := tag a w
  if t = zero then
    let m := neighbor a u x
    if Cslib.BitString.wordLt u m then pack u m zero else pack m u three
  else if t = one then pack u v (if x = rank a u v then zero else one)
  else pack u v (if y then two else if t = two then one else three)

def backward (a : Input) (s : Name) (c : Bool) :=
  let w := activeR a s
  let u := lo a w
  let v := hi a w
  let t := tag a w
  if c then pack u v (if t = zero ∨ t = one then one else three)
  else if t = zero then pack u u zero
  else if t = three then pack v v zero else pack u v two

theorem flags (hl : l.ok) : flagA a (L l) = l.colors.A ∧ flagT a (L l) = l.colors.T ∧
    leaf a (L l) = l.leaf := by
  simp only [flagA,flagT,leaf,read_L hl]
  cases l with
  | original u =>
    have hu : u.length = a.1 := hl.1
    have he := ends hu hu zero
    simp only [leftName,he.1,he.2.2]
    simp [Left.leaf,Left.colors,Pair.A,Pair.T,zero,two,three]
  | two e => simp [leftName,Left.leaf,Left.colors,Pair.A,Pair.T,zero,one,two,three]
  | four e =>
    cases h : rank a e.lo e.hi <;>
      simp [leftName,Left.leaf,Left.colors,Pair.A,Pair.T,h,zero,two,three]
  | six e =>
    cases h : rank a e.hi e.lo <;>
      simp [leftName,Left.leaf,Left.colors,Pair.A,Pair.T,h,zero,two,three]

theorem read_ok (r : Right a) (c : Bool) : (r.read c).ok := by
  cases r <;> cases c <;> simp [Right.read,Left.ok]
  · exact ⟨length_lo _,_,Edge.valid _⟩
  · exact ⟨length_hi _,_,adj_symm (Edge.valid _)⟩

theorem back_table (r : Right a) (c : Bool) :
    backward a (R r) c = leftName (r.read c) := by
  simp only [backward,read_R]
  cases r <;> cases c <;>
    simp [rightName,Right.read,leftName,zero,one,two,three]

theorem forward_read (r : Right a) (c : Bool) :
    forward a (L (r.read c)) r.color.1 r.color.2 = rightName r := by
  simp only [forward,read_L (read_ok r c)]
  cases r with
  | one e =>
    have hx := ends (length_lo e) (length_lo e) zero
    have he := (lt_iff ((length_lo e).trans (length_hi e).symm)).mpr e.sorted
    cases c <;> simp only [Right.read,Right.color,leftName,rightName,Bool.false_eq_true,
      ite_false,ite_true,hx.1,hx.2.2,tag_edge,lo_edge,hi_edge,neighbor_rank e.valid,he]
    simp [zero,one]
  | three e | five e =>
    cases c <;> simp [Right.read,Right.color,leftName,rightName,zero,one,two,three]
  | seven e =>
    have hx := ends (length_hi e) (length_hi e) zero
    have he := (lt_iff ((length_hi e).trans (length_lo e).symm)).not.mpr (not_lt.mpr e.sorted.le)
    cases c <;> simp only [Right.read,Right.color,leftName,rightName,Bool.false_eq_true,
      ite_false,ite_true,hx.1,hx.2.2,tag_edge,lo_edge,hi_edge,neighbor_rank (adj_symm e.valid)] <;>
      simp [zero,one,two,three,he]

theorem forward_table (h : Inc l r) :
    forward a (L l) r.color.1 r.color.2 = rightName r := by
  rw [← h]; exact forward_read _ _

end SmithOdd.Undirected.Book
