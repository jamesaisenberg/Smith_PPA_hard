module

public import SmithOdd.HalfPoly
public import SmithOdd.HubNetUniform

@[expose] public section

/-! The lookup circuit for a colored key. One of its two name fields is
active. The other must contain the zero name. -/
namespace SmithOdd.Pairing.Record

open Source Cslib.Complexity

def width (a : Known) := 1 + a.val.1 + a.val.1

def input (a : Known) (e : Logic.Key) :=
  e.1 :: ((if e.1 then zeroVertex a.val.1 else e.2) ++ (if e.1 then e.2 else zeroVertex a.val.1))

def flag (a : Known) (e : Logic.Key) (d : Bool) :=
  if d then Logic.incoming Prod.fst predCode succCode a.val e
  else Logic.outgoing Prod.fst predCode succCode a.val e

def candidate (a : Known) (e : Logic.Key) (d h : Bool) :=
  if e.1 = h then e.2 else if d then (Logic.prevKey predCode a.val e).2
  else (Logic.nextKey succCode a.val e).2

def key (a : Known) (u : List Bool) : Logic.Key :=
  let b := u.getD 0 false
  (b,if b then u.tail.drop a.val.1 else u.tail.take a.val.1)

def valid (a : Known) (u : List Bool) :=
  let e := key a u
  (u == input a e) && (flag a e true || flag a e false)

def F (z : Known × List Bool) : List Bool :=
  let a := z.1
  let e := key a z.2
  valid a z.2 :: flag a e false :: flag a e true ::
    (candidate a e false false ++ candidate a e false true ++
      candidate a e true false ++ candidate a e true true)

end SmithOdd.Pairing.Record
