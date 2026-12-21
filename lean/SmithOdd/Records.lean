module

public import SmithOdd.RecordField

@[expose] public section

/-! Two records. The left record is the source of the forward half.
The right record is the source of the reversed backward half. -/
namespace SmithOdd.Pairing.Record
open Block Schedule Net Source Cslib.Complexity

abbrev Machine := Net.Uniform encKnown width F
variable (M : Machine) (a : Known)

def span := width a + M.k a
def rest := a.val.1 + a.val.1 + M.k a
def src (d : Bool) := if d then span M a else 0
def dst (d : Bool) := if d then 0 else span M a

def out (o : ℕ) := (M.D a o).2
def gates (o : ℕ) := (M.D a o).1
def port (o : ℕ) (j : ℕ) := (out M a o).getD j Script.cold
def enable (o : ℕ) (d : Bool) := port M a o (if d then 2 else 1)
def part {α : Type} (n : ℕ) (d h : Bool) (L : List α) :=
  let start := if d then n+n else 0
  let j := if h then start+n else start
  ((L.drop 3).drop j).take n

def requireOne (l : Lit) : Spec := (test,neg l,neg l,neg l)
def guards (o : ℕ) := requireOne (port M a o 0) :: eqs (gates M a o)
def fill (s t : ℕ) (d h : Bool) :=
  field (if h then t+1+a.val.1 else t+1) a.val.1 (t+1) h
    (part a.val.1 d h (out M a s))
def copy (s t : ℕ) (d : Bool) :=
  fill M a s t d false ++ fill M a s t d true ++ gates M a t
def side (d : Bool) :=
  half (guards M a (src M a d)) (enable M a (src M a d) d)
    (src M a d+1) (dst M a d+1) (copy M a (src M a d) (dst M a d) d)

def program := side M a false ++ Script.undo (side M a true)

def tape (e : Logic.Key) := input a e ++ M.extend a (input a e)
def vacant (b : Bool) := b :: zeroVertex (rest M a)
def data (e : Logic.Event) :=
  if e.source then vacant M a e.otherColor ++ tape M a e.key
  else tape M a e.key ++ vacant M a e.otherColor
def setting (e : Logic.Event) (y : ℕ) := (false :: data M a e).getD y false
def place (e : Logic.Event) :=
  if e.source then (program M a).length - (pos e.clause + 1) else pos e.clause

def decode (z : Known × Script.Instance.Answer) : List Bool :=
  let d := !(z.2.1 == 1)
  let u := if d then z.2.2 else z.2.2.reverse
  d :: false :: false :: true :: u.tail.take z.1.val.1

end SmithOdd.Pairing.Record
