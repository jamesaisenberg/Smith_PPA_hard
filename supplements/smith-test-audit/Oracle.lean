import SmithOdd.LeafBook
import SmithOdd.ReadGlobal
import SmithOdd.HubVerifier
import Lean.Data.Json

/-! Test driver for the released definitions. No definitions in SmithOdd are modified.
    Run via compare.py, which sends a single JSON value to stdin. -/

open Cslib.Complexity SmithOdd SmithOdd.Undirected
open Lean (Json toJson fromJson? FromJson)

namespace Audit

abbrev Code := List (String × List ℕ) × List ℕ

structure Batch where
  width : ℕ
  neighbors : Code × Code
  leftRows : List String
  rightRows : List String
  deriving FromJson

def parseGate (g : String × List ℕ) :
    Except String (Cslib.Circuits.Boolean.Op × List ℕ) :=
  match g.1 with
  | "true"  => .ok (.const true, g.2)
  | "false" => .ok (.const false, g.2)
  | "and"   => .ok (.and, g.2)
  | "or"    => .ok (.or, g.2)
  | "not"   => .ok (.not, g.2)
  | other   => .error s!"unknown gate {other}"

def parseCode (c : Code) : Except String CircuitCode := do
  return (← c.1.mapM parseGate, c.2)

def binary (v : List Bool) : String :=
  String.ofList (v.map (fun b => if b then '1' else '0'))

def bits (s : String) : List Bool := s.toList.map (· == '1')

def observe (b : Batch) : Except String Json := do
  let a : Input := (b.width, ← parseCode b.neighbors.1, ← parseCode b.neighbors.2)
  let normalized := (normalize a).val
  let names := (List.range (2^b.width)).map fun k =>
    (List.range b.width).map fun j => k.testBit j
  let vertices := names.map fun u =>
    Json.mkObj [
      ("name", toJson (binary u)),
      ("neighbors", toJson [binary (fstN (a,u)), binary (sndN (a,u))]),
      ("odd", toJson (oddAt a u)),
      ("recover", toJson (binary (recover (a,u))))]
  return Json.mkObj [
    ("known", toJson (known a)),
    ("kept", toJson (normalized == a)),
    ("fixed", toJson (normalized == edgeInstance.val)),
    ("vertices", toJson vertices),
    ("left", toJson (b.leftRows.map fun s => binary (Book.leftOut a (bits s)))),
    ("right", toJson (b.rightRows.map fun s => binary (Book.rightOut a (bits s))))]

def selectors : Except String (List Json) := do
  let mut result := []
  for k in [:6] do
    for mask in [:(2^k : ℕ)] do
      let dirs := (List.range k).map fun j => mask.testBit j
      let c := (Hub.ReadChain.build dirs).ring
      let direct := Hub.ReadChain.emit id (c.r+·) k dirs
      unless c.legs == direct do
        throw s!"Inconsistent Lean wire lists at length {k}, mask {mask}"
      result := Json.mkObj [
        ("k", toJson k), ("mask", toJson mask), ("r", toJson c.r),
        ("n", toJson c.n), ("legs", toJson direct)] :: result
  return result.reverse

def K : Graph := ⟨[1,2,3,4],[(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩
def given : List ℕ := [1,2,3,4]

def k4 : Instance := by
  refine ⟨(K,given), ?_, ?_⟩
  · rintro ⟨v,hv⟩
    change v ∈ K.vertices at hv
    change Odd (K.induced.degree ⟨v,hv⟩)
    rw [← Hub.neighborhood_degree K hv]
    simp only [K,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with (rfl|rfl|rfl|rfl) <;> exact ⟨1,by decide⟩
  · simp [K,given,IsTour,Cycle.chain_coe_cons,List.isChain_cons_cons,Graph.toSimpleGraph_adj]

def k4Tests : List Json :=
  given.permutations.map fun p =>
    let w := certificate K.vertices p
    Json.mkObj [
      ("tour", toJson p), ("word", toJson (binary w)),
      ("decoded", toJson (Graph.decodeVertexList K.vertices w)),
      ("different", toJson (tourEdges p != tourEdges given)),
      ("accepted", toJson (verify (k4,w)))]

end Audit

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let data ← IO.ofExcept (Json.parse input)
  let batches : List Audit.Batch ← IO.ofExcept (fromJson? data)
  let rows ← IO.ofExcept (batches.mapM Audit.observe)
  let selectors ← IO.ofExcept Audit.selectors
  let result := Json.mkObj [
    ("rows", toJson rows), ("selectors", toJson selectors), ("k4", toJson Audit.k4Tests)]
  IO.println result.compress
