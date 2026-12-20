import SmithOdd.ColoredBook
import SmithOdd.CubeFormula
import SmithOdd.LeafStepsPoly

/-! Compile the SMITH schedule's actual guards and boundary conditions. -/
namespace SmithOdd.CubeFormula
open UL Cslib.Circuits ColoredCube ColoredBook Undirected Undirected.Book
open Pairing.Block Pairing.Script
open Turing.MultiTapeTM

variable {b : ℕ}

def wire (b i : ℕ) : Tree b :=
  if h : i-1 < b then
    if i = 0 then .const false else input (some (.inr ⟨i-1,h⟩))
  else .const false

def literal (b : ℕ) (l : Lit) : Tree b :=
  if l.2 then (wire b l.1).not else wire b l.1

def block (b : ℕ) (c : Spec) (on : Bool) : Tree b :=
  let x := literal b c.2.1
  let y := literal b c.2.2.1
  let z := literal b c.2.2.2
  let a := ((Formula.const on).and x).and y
  if c.1.1 then (if c.1.2 then .const (!on) else (z.xor a).not)
  else (a.and z).not

def start (b : ℕ) : List Step → Tree b
  | [] => .const false
  | t :: _ => (allOf (fun s => block b s true) (guard t)).and (block b (op t) (reverse t))

variable (t : CubePoint (dim b))

theorem wire_eval (i : ℕ) : evalBooleanFormulaBool (wire b i) t =
    setting (data (toPoint t)) i := by
  unfold wire setting
  split_ifs <;> rfl

theorem literal_eval (l : Lit) : evalBooleanFormulaBool (literal b l) t =
    Pairing.Block.read (setting (data (toPoint t))) l := by
  unfold literal Pairing.Block.read
  rw [← wire_eval]
  cases l.2 <;> simp [evalBooleanFormulaBool]

theorem block_eval (c : Spec) (on : Bool) : evalBooleanFormulaBool (block b c on) t =
    Pairing.Block.eval c (setting (data (toPoint t))) on := by
  have aux : ∀ p q : Bool, (!(p ^^ q)) = (p == q) := by decide
  unfold block Pairing.Block.eval
  simp only [← literal_eval]
  split_ifs <;> simp only [evalBooleanFormulaBool, Formula.eval_const, Formula.eval_and, Formula.eval_not, Formula.eval_xor, aux]

theorem start_eval (l : List Step) :
    evalBooleanFormulaBool (start b l) t = true ↔ Start (setting (data (toPoint t))) l := by
  cases l with
  | nil => exact iff_of_false Bool.false_ne_true id
  | cons s l =>
    simp only [start, boolAnd, Start, Before, At, Pass, block_eval]
    refine and_congr ?_ Iff.rfl
    unfold evalBooleanFormulaBool
    rw [eval_allOf]
    exact forall_congr' fun c => forall_congr' fun _ => by rw [← block_eval]; rfl

theorem literal_size (b : ℕ) (l : Lit) : (literal b l).nodeCount ≤ 2 := by
  unfold literal wire
  split_ifs <;> simp [input]

theorem block_size (b : ℕ) (c : Spec) (on : Bool) : (block b c on).nodeCount ≤ 24 := by
  have h1 := literal_size b c.2.1
  have h2 := literal_size b c.2.2.1
  have h3 := literal_size b c.2.2.2
  unfold block
  split_ifs <;> simp only [nodes_not,nodes_and,nodes_xor,nodes_const] <;> omega

theorem start_size (b j : ℕ) (l : List Step) :
    (start b (l.drop j)).nodeCount ≤ 25*(encSteps l).length+26 := by
  cases he : l.drop j with
  | nil => simp [start]
  | cons s u =>
    have hm : s ∈ l := List.mem_of_mem_drop (i := j) (by rw [he]; simp)
    have hg : (guard s).length ≤ (encSteps l).length :=
      (length_le_length_encList encSpec _).trans <|
        (length_le_encProd_left encSpecs (encProd encSpec encBool) s.2).trans <|
          (length_le_encProd_right encNat _ s).trans <| length_le_encList_of_mem encStep hm
    rw [start, nodes_and]
    have h₁ := nodes_allOf (f := fun c => block b c true) (guard s) 24
      (fun c => block_size b c true)
    have h₂ := block_size b (op s) (reverse s)
    omega

variable (M : Books) (z : Known)

def boundaries : Boundaries (schedule M z) where
  F j := start (width M z) ((program M z).drop j)
  correct _ t := start_eval t _

def construct : ColoredCubeRepresentation := rep (boundaries M z)

theorem construct_ok : (construct M z).IsWellFormed :=
  wellFormed _ (lt_of_lt_of_le (by decide : 0 < 3) (width_ge M z))

theorem construct_size (e : CubeEventIndex (construct M z).n) :
    booleanFormulaNodeCount ((construct M z).E e) ≤
      3*width M z + 4*(25*(encSteps (program M z)).length+26)+9 :=
  size_bound (boundaries M z) _ (fun j => start_size _ j _) e

theorem program_bound (e : CubeEventIndex (construct M z).n) :
    booleanFormulaNodeCount ((construct M z).E e) ≤
      103*(encSteps (program M z)).length + 113 := by
  have h := length_le_length_encList encStep (program M z)
  rw [program_length] at h
  change width M z + 1 ≤ (encSteps (program M z)).length at h
  have hh := construct_size M z e
  omega

theorem polynomial_size :
    ∃ sizeBound : ℕ → ℕ, Cslib.PolynomiallyBounded sizeBound ∧
      ∀ (a : Known) (e : CubeEventIndex (construct M a).n),
        booleanFormulaNodeCount ((construct M a).E e) ≤ sizeBound (encKnown a).length := by
  obtain ⟨c,d,h⟩ := (program_poly M).polyBounded_length.exists_le
  refine ⟨fun n => 103 * (c * (n+1)^d) + 113,by fun_prop,fun a e => ?_⟩
  exact (program_bound M a e).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h a)) _)

end SmithOdd.CubeFormula
