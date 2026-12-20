module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! Finite pairing calculations for the directed SMITH construction.
Vertices are numbered 0 to n-1. Inside and outside edges are kept separate,
so a doubled pair closes a two-contact circuit. All tables use kernel reduction. -/
namespace SmithOdd.Pairing
abbrev Wire := ℕ × ℕ
abbrev Wiring := List Wire

def partner (k : ℕ) : Wiring → ℕ
  | [] => k
  | (a,b) :: ws => if k == a then b else if k == b then a else partner k ws

def removeAt (k : ℕ) (ws : Wiring) : Wiring :=
  ws.filter fun (a,b) => k != a && k != b

/-- A command is legal when the pivot and the two other contacts are distinct,
and the named contacts actually form a wire. -/
def legal (ws : Wiring) (cmd : Wire) : Bool :=
  cmd.1 != 0 && cmd.2 != 0 && cmd.1 != cmd.2 && partner cmd.1 ws == cmd.2

def step (ws : Wiring) (cmd : Wire) : Wiring :=
  (0,cmd.1) :: (partner 0 ws,cmd.2) :: removeAt cmd.1 (removeAt 0 ws)

def legalWord (ws : Wiring) : List Wire → Bool
  | [] => true
  | cmd :: rest => legal ws cmd && legalWord (step ws cmd) rest

def history (ws : Wiring) : List Wire → List Wiring
  | [] => [ws]
  | cmd :: rest => ws :: history (step ws cmd) rest

def follow (a b : Wiring) (v : ℕ) : ℕ → List ℕ
  | 0 => [v]
  | k+1 => v :: follow b a (partner v a) k

/-- Every contact appears once, followed by the starting contact.
The input matchings must separately be valid for the circuit interpretation. -/
def oneCircuit (n : ℕ) (a b : Wiring) : Bool :=
  let visited := follow a b 0 n
  visited[n]? == some 0 && decide (visited.take n).Nodup &&
    (List.range n).all (fun i => (visited.take n).contains i)

def isMatching (n : ℕ) (a : Wiring) : Bool :=
  let labels := a.flatMap fun (u,v) => [u,v]
  labels.length == n && (List.range n).all (fun i => labels.contains i)

def same (n : ℕ) (a b : Wiring) : Bool :=
  (List.range n).all fun k => partner k a == partner k b

def initial8 : Wiring := [(0,1),(2,3),(4,5),(6,7)]
def initial14 : Wiring := initial8 ++ [(8,9),(10,11),(12,13)]

def signal (x : ℕ) (b : Bool) : Wiring :=
  if b then [(x,x+3),(x+2,x+5),(x+4,x+1)] else [(x,x+1),(x+2,x+3),(x+4,x+5)]

def inputs (f y : Bool) : Wiring := (0,13) :: signal 1 f ++ signal 7 y
def table (ws : Wiring) : List Bool :=
  [oneCircuit 14 ws (inputs false false), oneCircuit 14 ws (inputs false true),
   oneCircuit 14 ws (inputs true false), oneCircuit 14 ws (inputs true true)]

/-- Encode the truth table in order 00,01,10,11 as a four-bit numeral. -/
def code (ws : Wiring) : ℕ :=
  (table ws).foldl (fun acc b => 2 * acc + b.toNat) 0

def routeB : Wiring := [(10,11),(9,8),(5,4),(1,11)]
def routeA : Wiring := [(4,5),(8,9),(5,1),(2,3),(10,11),(3,5),(8,1),(5,10),(2,11)]
def pre : Wiring := routeB.foldl step initial14
def post : Wiring := routeA.foldl step initial14
def third : Wiring := step pre (3,2)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem write_matching :
    legalWord initial14 (routeB ++ [(2,3)]) = true ∧ legalWord initial14 routeA = true ∧
    same 14 (step pre (2,3)) post = true ∧
    same 14 third [(0,3),(1,2),(4,9),(5,11),(6,7),(8,10),(12,13)] = true := by
  decide +kernel

theorem write_before :
    (history initial14 routeB).map code = [15,15,10,15,10] := by decide +kernel

theorem write_after :
    (history initial14 routeA).map code = [15,15,15,15,15,11,11,11,13,9] := by decide +kernel

theorem write_third : table third = [false, false, true, true] := by decide +kernel

def childCheck (ext cmds : Wiring) : Bool :=
  isMatching 8 ext && legalWord initial8 cmds &&
    same 8 (cmds.foldl step initial8) [(0,1),(2,5),(3,6),(4,7)] &&
    (history initial8 cmds).all (fun ws => isMatching 8 ws && oneCircuit 8 ws ext)

theorem forward_read :
    childCheck [(0,7),(1,2),(3,4),(5,6)] [(2,3),(4,5),(6,7),(1,3)] = true := by
  decide +kernel

theorem backward_read :
    childCheck [(0,2),(1,7),(3,4),(5,6)] [(5,4),(3,2),(7,6),(1,4)] = true := by
  decide +kernel

theorem special_read :
    childCheck [(0,7),(1,2),(3,5),(4,6)] [(5,4),(3,2),(1,4),(6,7),(4,3),(1,7)] = true := by
  decide +kernel

end SmithOdd.Pairing

namespace SmithOdd.Pairing
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Quotient of the exterior by suppressing paths. A separate loop takes
priority over the pairing of the four remaining contacts. -/
inductive Exterior where
  | detached | first | second | thirdWay
  deriving DecidableEq

def pair0 : Wiring := [(0,1),(2,3)]
def pair1 : Wiring := [(0,2),(1,3)]
def pair2 : Wiring := [(0,3),(1,2)]

def pass (ws : Wiring) : Exterior → Bool
  | .detached => false
  | .first => oneCircuit 4 ws pair0
  | .second => oneCircuit 4 ws pair1
  | .thirdWay => oneCircuit 4 ws pair2

/-- Once the exterior has been compressed, the third matching detects
a change for every possible exterior, including a detached loop. -/
theorem third_xor (o : Exterior) :
    pass pair2 o = (pass pair0 o ^^ pass pair1 o) := by
  cases o <;> decide +kernel

theorem protected_exit (o : Exterior) (h : pass pair0 o = pass pair1 o) :
    pass pair2 o = false := by
  rw [third_xor, h]
  cases pass pair1 o <;> rfl

def gate : Wiring := [(2,3),(8,9),(3,1)]

theorem gate_preserves :
    legalWord initial14 gate = true ∧
    (history initial14 gate).map code = [15,15,15,15] ∧
    same 14 (gate.foldl step initial14)
      [(0,3),(1,8),(2,9),(4,5),(6,7),(10,11),(12,13)] = true := by
  decide +kernel

/-- Eliminate one fixed bridge, joining the two formerly exposed partners.
Meeting its own other end would create a detached loop. -/
def contract (ws : Wiring) (bridge : Wire) : Option Wiring :=
  let a := partner bridge.1 ws
  let b := partner bridge.2 ws
  if a == bridge.2 || a == bridge.1 || b == bridge.2 then none
  else some ((a,b) :: removeAt bridge.1 (removeAt bridge.2 ws))

def reduceWires (ws : Wiring) : List Wire → Option Wiring
  | [] => some ws
  | x :: xs => (contract ws x).bind (fun u => reduceWires u xs)

def gateOutput (x y : Bool) : Option Wiring :=
  reduceWires (signal 1 x ++ signal 7 y) [(1,8),(2,9),(6,7)]

def visibleSignal (b : Bool) : Wiring :=
  if b then [(3,10),(4,11),(5,12)] else [(3,4),(5,10),(11,12)]

/-- Contact 12 is continued to the return 13 by a final plain wire. -/
theorem gate_contracts (x y : Bool) :
    (gateOutput x y).map (same 13 (visibleSignal (x && y))) = some true := by
  cases x <;> cases y <;> decide +kernel

def readTest (b : Bool) : List Bool :=
  (history initial8 [(2,3),(5,4)]).map (fun ws => oneCircuit 8 ws ((0,7) :: signal 1 b))

theorem read_test (b : Bool) : readTest b = [true,true,b] := by
  cases b <;> decide +kernel

theorem write_contracts (x : Bool) :
    (reduceWires third (signal 1 x)).map (same 14 [(0,7),(8,10),(9,11),(12,13)]) =
      if x then some true else none := by
  cases x <;> decide +kernel

theorem all_matchings :
    [false,true].all (fun f => [false,true].all (fun y => isMatching 14 (inputs f y))) = true ∧
    (history initial14 gate ++ history initial14 routeB ++ history initial14 routeA ++ [third]).all
      (isMatching 14) = true := by
  decide +kernel

end SmithOdd.Pairing
