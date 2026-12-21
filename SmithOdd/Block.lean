module
public import SmithOdd.TilePlaced
public import SmithOdd.HubGrid

/-! Three kinds of instruction with literal operands. Variable 0
denotes false. A clause uses the negated literals as test inputs. -/
@[expose] public section
namespace SmithOdd.Pairing.Block
open Schedule

abbrev Lit := ℕ × Bool
abbrev Kind := Bool × Bool
abbrev Spec := Kind × Lit × Lit × Lit
abbrev ArraySpec := ℕ → Spec

def test : Kind := (false,false)
def write : Kind := (true,false)
def choice : Kind := (true,true)
def read (v : Setting) (l : Lit) := v l.1 ^^ l.2
def neg (l : Lit) : Lit := (l.1,!l.2)

def ids (c : Spec) : Grid.Triple := (c.2.1.1,c.2.2.1.1,c.2.2.2.1)
def signs (c : Spec) : Tile.Signs := (c.2.1.2,c.2.2.1.2,c.2.2.2.2)
def template (op : Kind) : Routes :=
  if op.1 then (if op.2 then Tile.choice else Tile.write) else Tile.test
def run (a : ℕ) (c : Spec) : Routes := Tile.put a (signs c) (template c.1)
def table (A : ArraySpec) (i : ℕ) := run (Grid.left i) (A i)
def rows (A : ArraySpec) (i : ℕ) := ids (A i)
def eval (c : Spec) (v : Setting) (b : Bool) :=
  let x := read v c.2.1
  let y := read v c.2.2.1
  let z := read v c.2.2.2
  if c.1.1 then (if c.1.2 then !b else z == (b && x && y))
  else !(b && x && y && z)

def judgeAt (A : ArraySpec) (v : Setting) := judge Grid.address (Grid.data (rows A) v)

theorem good (a : ℕ) (c : Spec) : Good (run a c) := by
  apply Tile.good
  unfold template
  split_ifs <;> first | exact Tile.write_good | exact Tile.test_good | exact Tile.choice_good

theorem base_eq (a : ℕ) (c : Spec) :
    base (run a c) = Tape.rename (Tile.label a (signs c)) Tile.pairs := by
  unfold run template
  split_ifs <;> rfl

theorem starts (N : ℕ) (A : ArraySpec) : Grid.Starts N (table A) := by
  intro i hi
  have hs := (good (Grid.left i) (A i)).start
  refine ⟨hs,?_⟩
  change SameMates _ (base (run _ _))
  rw [base_eq]
  exact SameMates.perm (Tile.base_perm _ _).symm (Grid.raw_region hi).sparse.nodup

theorem local_ok (c : Spec) (a : ℕ) (v : Setting) (b : Bool) :
    Tile.LocalOK a (run a c)
      (Grid.ports a (v (ids c).1) (v (ids c).2.1) (v (ids c).2.2)) b (eval c v b) := by
  apply Tile.put_ok
  unfold template eval
  split_ifs
  · exact Tile.choice_ok _ _ _ _
  · exact Tile.write_ok _ _ _ _
  · exact Tile.test_ok _ _ _ _

theorem accepts (A : ArraySpec) (i : ℕ) (v : Setting) (b : Bool) :
    judgeAt A v i (side (table A i) b) ↔ eval (A i) v b = true :=
  (local_ok (A i) _ v b).exact

theorem sound (N : ℕ) (A : ArraySpec) (v : Setting) :
    Sound (Grid.domain N) (table A) (judgeAt A v) where
  equiv i _ U V hu hv he := by
    simp only [judgeAt,judge,through,he.color_iff hu hv]
  rest i hi := by
    have h := (starts N A i hi).2
    intro g hu hz
    have hp := (h.color_iff (Grid.raw_region hi).sparse (starts N A i hi).1 g).mpr hu
    exact Tile.rest (Grid.left i) (v (rows A i).1) (v (rows A i).2.1) (v (rows A i).2.2) g hp hz
  preserve i _ b := (local_ok (A i) _ v b).safe

end SmithOdd.Pairing.Block
