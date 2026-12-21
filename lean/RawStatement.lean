/-
Copyright (c) 2026 Samuel Schlesinger and Christian Reitwiessner (adapted definitions).
Released under the Apache License 2.0. See LICENSE and NOTICE.
Adapted from Solution.lean at 3760210dac31da73c08c032327bc171448562a6c.
The proof now applies the four-read construction in MainTheorem.lean.
This file specializes the circuit, encoding and LEAF definitions of CSLib Frontier
at 7c25159ebb6c524deab1ccb0128ec99b9b4c1baf. It states the graph problem on raw lists.
-/
import MainTheorem
import Cslib.Computability.Circuit.Boolean.Basic
import Cslib.Computability.Encoding.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Proof of the reduction from circuit LEAF to odd-degree SMITH

The input gives two possible neighbors for each bit string of a fixed length.
Keep only mutual proposals between distinct strings. At a vertex of degree one
the two possible neighbors may coincide. If zero has even degree it is an answer.
Otherwise find a different vertex of degree one.

The output consists of a finite simple undirected graph of odd degrees and a
Hamiltonian cycle. Every vertex except the endpoints of one edge has degree three,
and the endpoints have equal degrees. A second cycle exists, and **any** cycle with
a different undirected edge set yields a LEAF answer. Neither the exceptional
edge nor a choice of traversal direction is given to the decoder.

This is the hardness reduction in James Aisenberg, *Odd-degree SMITH is
PPA-complete*. The separate membership argument is outside this statement.
-/



namespace SmithReduction

open Cslib Cslib.Encoding Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- A circuit lists its gates in evaluation order and then its output wire numbers.
Each gate specifies an operation and a list of input wire numbers. -/
abbrev Code := List (Op × List ℕ) × List ℕ

/-- The width of a vertex name and the two neighbor circuits. -/
abbrev Input := ℕ × Code × Code

/-- A graph is presented by a vertex list and an edge list. -/
abbrev GraphData := List ℕ × List (ℕ × ℕ)

/-- The entire output, including the given tour. There are no auxiliary labels or proofs. -/
abbrev Output := GraphData × List ℕ

/-- A unary natural number is a string of that many ones. -/
def unary : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun _ _ h => by simpa using congrArg List.length h⟩

/-- The five gate symbols in the order false, true, NOT, AND, OR. -/
def tag : Op → ℕ
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

/-- Write the operation number in unary. -/
def encodeOp : Op ↪ List Bool :=
  ⟨fun op => unary (tag op), unary.injective.comp (show Function.Injective tag by decide)⟩

/-- CSLib's framed lists and pairs, with wire indices in binary. -/
def encodeCode : Code ↪ List Bool :=
  encProd (encList (encProd encodeOp (encList encNat))) (encList encNat)

/-- Count the width in unary and both circuits in full. -/
def encodeInput : Input ↪ List Bool :=
  encProd unary (encProd encodeCode encodeCode)

/-- Encode every vertex, both endpoints of every edge and the entire tour in binary
using the same list and pair framing. -/
def encodeOutput : Output ↪ List Bool :=
  encProd (encProd (encList encNat) (encList (encProd encNat encNat))) (encList encNat)

/-- A deterministic binary multitape Turing machine computes the encoded output.
Its time and space bounds are polynomial in the length of the encoded input. -/
def PolyTime {α β : Type} (f : α → β) (src : α ↪ List Bool) (dst : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f src dst t s

/-- Append one Boolean gate value. Wire numbering begins at zero with the input bits.
Missing arguments and invalid wire references read false. -/
def step (values : List Bool) (gate : Op × List ℕ) : List Bool :=
  match gate with
  | (op, args) =>
    values ++ [interpretation op fun i => args[i.val]?.elim false (values.getD · false)]

/-- Read the designated outputs, truncate to width n and pad short results with zeros. -/
def proposal (n : ℕ) (c : Code) (u : List Bool) : List Bool :=
  let values := c.1.foldl step u
  let w := c.2.map fun o => values.getD o false
  w.take n ++ List.replicate (n - w.length) false

/-- The first proposed neighbor of u. -/
def left (a : Input) (u : List Bool) := proposal a.1 a.2.1 u

/-- The second proposed neighbor of u. -/
def right (a : Input) (u : List Bool) := proposal a.1 a.2.2 u

/-- An edge requires distinct endpoints and a proposal in both directions. -/
def adjacent (a : Input) (u v : List Bool) : Bool :=
  decide (u ≠ v ∧ (left a u = v ∨ right a u = v) ∧ (left a v = u ∨ right a v = u))

/-- Exactly one distinct neighbor survives. Count the second proposal only if new. -/
def isLeaf (a : Input) (u : List Bool) : Bool :=
  adjacent a u (left a u) !=
    (adjacent a u (right a u) && decide (right a u ≠ left a u))

/-- The all-zero word is a valid answer exactly when its degree is even.
A nonzero word is a valid answer exactly when it is a leaf. -/
def solves (a : Input) (u : List Bool) : Prop :=
  u.length = a.1 ∧ (isLeaf a u == decide (u ≠ List.replicate a.1 false)) = true

/-- Forget orientations, loops and multiplicities on the edge list. -/
def simple (g : GraphData) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ g.2

/-- Restrict to the declared vertices so no other endpoint contributes to a degree. -/
def graph (g : GraphData) : SimpleGraph {v // v ∈ g.1} :=
  (simple g).induce {v | v ∈ g.1}

/-- The number of distinct declared neighbors of a vertex. -/
noncomputable def degree (g : GraphData) (v : {x // x ∈ g.1}) : ℕ :=
  ((graph g).neighborSet v).ncard

/-- All degrees are odd. The endpoints of one edge have equal degrees and all
remaining vertices are cubic. This permits the two endpoints to be cubic too. -/
def shape (g : GraphData) : Prop :=
  (∀ v, Odd (degree g v)) ∧
  ∃ u v, (graph g).Adj u v ∧ degree g u = degree g v ∧
    ∀ x, x ≠ u → x ≠ v → degree g x = 3

/-- A tour visits each declared vertex once, has length at least three and uses
an edge at each cyclic step, including the step from the last vertex to the first. -/
def tour (g : GraphData) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ g.1) ∧ 3 ≤ p.length ∧
    (p : Cycle ℕ).Chain (simple g).Adj

/-- The set of unordered consecutive pairs, including the closing edge. -/
def edges (p : List ℕ) : Finset (Sym2 ℕ) :=
  ((p.zip (p.drop 1 ++ p.take 1)).map (fun e => s(e.1, e.2))).toFinset

/-- Another Hamiltonian cycle, excluding rotations and reversals of the supplied one. -/
def another (b : Output) (p : List ℕ) : Prop :=
  tour b.1 p ∧ edges p ≠ edges b.2

/-! ## Agreement with the development

These lemmas compare the independently stated problem with the project types.
In particular the representation change costs no computation, since it leaves
both the input and the output bit strings unchanged. -/

open Cslib.Complexity

/-- The gate codes are precisely those used by the original development. -/
theorem gate_eq : encodeOp = Cslib.Circuits.Boolean.encOp := by
  ext op : 1
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

/-- The same width and the same two circuits have identical encodings. -/
theorem input_eq : encodeInput = encLeaf := by
  unfold encodeInput encodeCode
  rw [gate_eq]
  rfl

/-- The single-gate semantics coincide, including on a malformed argument list. -/
theorem step_eq : step = fun values gate =>
    Cslib.Circuits.evalCodeStep interpretation false (values, gate) := by
  funext values gate
  rcases gate with ⟨op, args⟩
  rfl

/-- Circuit evaluation agrees, including truncation and padding. -/
theorem proposal_eq : proposal = evalCircuitCode := by
  funext n c u
  unfold proposal
  rw [step_eq]
  rfl

/-- The total relation has the same answers for all widths and all circuit codes. -/
theorem solves_iff (a : Input) (u : List Bool) : solves a u ↔ Leaf a u := by
  unfold solves isLeaf adjacent left right
  rw [proposal_eq]
  rcases a with ⟨n, x, y⟩
  rfl

/-- Erase the graph wrapper and the proofs of the odd degree and tour promises. -/
def lists (b : SmithOdd.Instance) : Output :=
  ((b.val.1.vertices, b.val.1.edges), b.val.2)

/-- This erasure preserves the complete output word. -/
theorem output_eq (b : SmithOdd.Instance) :
    encodeOutput (lists b) = SmithOdd.encSMITH b := rfl

/-- Degree is cardinality of the neighbor set in the very same induced graph. -/
theorem degree_eq (g : Graph) (v : {x // x ∈ g.vertices}) :
    degree (g.vertices, g.edges) v = g.induced.degree v :=
  g.induced.ncard_neighborSet v

/-- The shape and tour assertions after erasure. -/
theorem promised (b : SmithOdd.Instance) (h : SmithOdd.TwoHubs.Shape b.val.1) :
    shape (lists b).1 ∧ tour (lists b).1 (lists b).2 := by
  obtain ⟨u, v, hadj, heq, hthree⟩ := h
  refine ⟨⟨fun w => ?_, u, v, hadj, ?_, fun x hx hy => ?_⟩, b.property.2⟩
  · exact (degree_eq b.val.1 w).symm ▸ b.property.1 w
  · exact (degree_eq b.val.1 u).trans (heq.trans (degree_eq b.val.1 v).symm)
  · exact (degree_eq b.val.1 x).trans (hthree x hx hy)

/-- Identical unordered edge sets are excluded on both sides. -/
theorem another_iff (b : SmithOdd.Instance) (p : List ℕ) :
    another (lists b) p ↔ SmithOdd.Another b p := Iff.rfl

/-- One pair of polynomial-time functions works for every LEAF input. The builder
always produces a promised instance with a second tour. The decoder takes the original
input and any second tour, even if that tour omits the exceptional edge. -/
theorem leaf_to_odd_smith :
    ∃ (build : Input → Output) (decode : Input × List ℕ → List Bool),
      PolyTime build encodeInput encodeOutput ∧
      PolyTime decode (encProd encodeInput (encList encNat)) encBits ∧
      (∀ a, shape (build a).1 ∧ tour (build a).1 (build a).2) ∧
      (∀ a, ∃ p, another (build a) p) ∧
      (∀ a p, another (build a) p → solves a (decode (a, p))) := by
  obtain ⟨_, f, d, _, _, hf, hd, hsize, _, hex, hall⟩ := SmithOdd.Short.Geometry.main
  have hs (a) : SmithOdd.TwoHubs.Shape (f a).val.1 := by
    obtain ⟨_,_,_,_,_,_,u,v,h,hu,hv,hrest⟩ := hsize a
    exact ⟨u,v,h,hu.trans hv.symm,hrest⟩
  refine ⟨fun a => lists (f a), d, ?_, ?_, fun a => promised (f a) (hs a), ?_, ?_⟩
  · rw [input_eq]
    exact (ComputableInPolyTime.of_enc_eq (g := fun a => lists (f a))
      (encD := encodeOutput) hf (fun a => output_eq (f a))).exists_bounds
  · rw [input_eq]
    exact hd.exists_bounds
  · intro a
    obtain ⟨p, hp⟩ := hex a
    exact ⟨p, (another_iff _ _).mpr hp⟩
  · intro a p hp
    have h := (another_iff (f a) p).mp hp
    exact (solves_iff _ _).mpr (hall a p h.1 h.2)

end SmithReduction

#print axioms SmithReduction.leaf_to_odd_smith
