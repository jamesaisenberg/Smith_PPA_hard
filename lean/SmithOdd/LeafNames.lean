module
public import SmithOdd.LeafBoundary
public import SmithOdd.HubNetUniform

/-! The two endpoint names and a three-bit tag specify a vertex in
the subdivision. Only one name field of each record is enabled. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity

def zero : Name := [false,false,false]
def one : Name := [false,true,false]
def two : Name := [true,false,false]
def three : Name := [true,true,false]

def size (a : Input) := a.1 + a.1 + 3
def pack (u v tag : Name) := u ++ (v ++ tag)

def leftName {a : Input} : Left a → Name
  | .original u => pack u u zero
  | .two e => pack e.lo e.hi one
  | .four e => pack e.lo e.hi two
  | .six e => pack e.lo e.hi three

def rightName {a : Input} : Right a → Name
  | .one e => pack e.lo e.hi zero
  | .three e => pack e.lo e.hi one
  | .five e => pack e.lo e.hi two
  | .seven e => pack e.lo e.hi three

def slot (a : Input) (b : Bool) (u : Name) := if b then u else zeroVertex (size a)
def third (x y : Bool) := !x && !y

def leftForm (a : Input) (c : Bool) (u : Name) := c :: (slot a (!c) u ++ slot a c u)
def rightForm (a : Input) (x y : Bool) (u : Name) :=
  x :: y :: third x y :: (slot a (third x y) u ++ (slot a x u ++ slot a y u))

def L {a : Input} (l : Left a) := leftForm a l.color (leftName l)
def R {a : Input} (r : Right a) := rightForm a r.color.1 r.color.2 (rightName r)
def leftWidth (a : Input) := 1 + size a + size a
def rightWidth (a : Input) := 3 + size a + size a + size a

def activeL (a : Input) (s : Name) :=
  if s.getD 0 false then (s.drop 1).drop (size a) else (s.drop 1).take (size a)
def activeR (a : Input) (s : Name) :=
  let f := s.drop 3
  if s.getD 0 false then (f.drop (size a)).take (size a)
  else if s.getD 1 false then (f.drop (size a)).drop (size a) else f.take (size a)

def lo (a : Input) (s : Name) := s.take a.1
def hi (a : Input) (s : Name) := (s.drop a.1).take a.1
def tag (a : Input) (s : Name) := (s.drop a.1).drop a.1

variable {a : Input} {l : Left a} {r : Right a} {u v : Name}

theorem left_size (h : l.ok) : (leftName l).length = size a := by
  have he : Payload.spelling l = l.color :: leftName l := by cases l <;> rfl
  have ht := Payload.spelling_length h
  rw [he,List.length_cons] at ht
  unfold size; omega

theorem right_size (r : Right a) : (rightName r).length = size a := by
  cases r <;> simp [rightName,pack,zero,one,two,three,size,adj_len (Edge.valid _),
    adj_len (adj_symm (Edge.valid _)),Nat.add_assoc]

@[simp] theorem size_zero (a : Input) : (zeroVertex (size a)).length = size a := length_zeroVertex _

theorem color_ok (r : Right a) : ¬(r.color.1 = true ∧ r.color.2 = true) := by
  cases r <;> simp [Right.color]

theorem length_L (h : l.ok) : (L l).length = leftWidth a := by
  simp [L,leftForm,slot,leftWidth,left_size h,apply_ite List.length]; omega

theorem length_R (r : Right a) : (R r).length = rightWidth a := by
  simp [R,rightForm,slot,rightWidth,right_size r,apply_ite List.length]; omega

theorem read_L (h : l.ok) : activeL a (L l) = leftName l := by
  cases hc : l.color <;> simp [activeL,L,leftForm,hc,slot,List.take_left' (left_size h),
    List.drop_left' (size_zero a)]

theorem read_R (r : Right a) : activeR a (R r) = rightName r := by
  have h := color_ok r
  cases hx : r.color.1 <;> cases hy : r.color.2 <;>
    simp [activeR,R,rightForm,hx,hy,slot,third,List.take_left' (right_size r),
      List.drop_left' (size_zero a)] at h ⊢

theorem length_lo (e : Edge a) : e.lo.length = a.1 := adj_len (adj_symm e.valid)
theorem length_hi (e : Edge a) : e.hi.length = a.1 := adj_len e.valid

theorem ends (hu : u.length = a.1) (hv : v.length = a.1) (t : Name) :
    lo a (pack u v t) = u ∧ hi a (pack u v t) = v ∧ tag a (pack u v t) = t := by
  simp [pack,lo,hi,tag,List.take_left' hu,List.drop_left' hu,List.take_left' hv,List.drop_left' hv]

end SmithOdd.Undirected.Book
