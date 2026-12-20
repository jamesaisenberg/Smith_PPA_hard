import SmithOdd.LeafTables

/-! A small cross-check of Section 2 against the source definitions themselves.
The initial circuit prints true. An empty output list pads to false. -/

open SmithOdd.Undirected SmithOdd.Undirected.Book

namespace SmithExample

def edge01 : Input := (1, ([(.const true, [])], [1]), ([], []))

def bits (s : String) := s.toList.map (· == '1')

-- These rows are printed by python/example.py and embedded in the explorer.
def vertices : List (String × String) :=
  [("00000", "00000000000"),
   ("01000", "001010000000000000"),
   ("01010", "10000001010"),
   ("01010", "100000000101000000"),
   ("01100", "00110000000"),
   ("01100", "010000000000001100"),
   ("01110", "10000001110"),
   ("01110", "001011100000000000"),
   ("11000", "01100000000")]

def row (i : Nat) := bits (vertices[i]?.getD ("", "")).2
def name (i : Nat) := bits (vertices[i]?.getD ("", "")).1

def agrees (i : Nat) : Bool :=
  let l := i + i % 2
  let r := i + 1 - i % 2
  let x := (row r).getD 0 false
  let y := (row r).getD 1 false
  let c := (row l).getD 0 false
  checkL edge01 (row l) && checkR edge01 (row r) &&
    activeL edge01 (row l) == name l && activeR edge01 (row r) == name r &&
    forward edge01 (row l) x y == name r &&
    backward edge01 (row r) c == name l

#guard known edge01
#guard (List.range 8).all agrees
#guard [0, 2, 4, 6, 8].map (fun i => [flagA edge01 (row i),
  flagT edge01 (row i), leaf edge01 (row i)]) ==
  [[true, false, true], [true, false, false], [true, true, false],
   [false, true, false], [true, false, true]]
#guard (SmithOdd.Undirected.normalize (0, ([], []), ([], []))).val == edgeInstance.val
#guard recover ((0, ([], []), ([], [])), [true]) == []

end SmithExample
