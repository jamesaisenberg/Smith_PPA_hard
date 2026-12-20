import SmithOdd.ChevalleyDefs
import SmithOdd.ColoredCube

/-! Turn clock predicates into the formula trees of UL.Def.def_4_0.
The coordinate on which an edge is tested is deleted syntactically. -/
namespace SmithOdd.CubeFormula

open UL Cslib.Circuits SmithOdd.ColoredCube
variable {b n : ℕ}

abbrev dim (b : ℕ) := b + b + 1
abbrev Tree (b : ℕ) := BooleanFormula (dim b)

/-- Tag first, then the clock, then the data. -/
def index (b : ℕ) : Coord b ≃ Fin (dim b) :=
  (Equiv.optionCongr finSumFinEquiv).trans (finSuccEquiv _).symm

def eventIndex (b : ℕ) : Event b ≃ CubeEventIndex (dim b) := Equiv.optionCongr (index b)

def toPoint (t : CubePoint (dim b)) : Point b := fun c => f2ToBool (t (index b c))
def ofPoint (w : Point b) : CubePoint (dim b) :=
  fun i => boolToF2 (w ((index b).symm i))

@[simp] theorem bit_field : ∀ a, f2ToBool (boolToF2 a) = a := by decide
@[simp] theorem field_bit : ∀ a, boolToF2 (f2ToBool a) = a := by decide
@[simp] theorem to_of (w : Point b) : toPoint (ofPoint w) = w := by
  funext c
  simp [ofPoint, toPoint]
@[simp] theorem of_to (t : CubePoint (dim b)) : ofPoint (toPoint t) = t := by
  funext i
  simp [ofPoint, toPoint]

/-- The field interpretation agrees with evaluation on Boolean words. -/
theorem eval_field (f : BooleanFormula n) (t : CubePoint n) :
    evalBooleanFormula f t = boolToF2 (evalBooleanFormulaBool f t) := by
  unfold evalBooleanFormula evalBooleanFormulaBool
  induction f with
  | input i => exact (field_bit _).symm
  | gate op args ih =>
    rw [Formula.eval_gate,Formula.eval_gate]
    simp only [ih]
    cases op with
    | const v => rfl
    | not =>
      have aux : ∀ a : Bool, (1:ZMod 2) + boolToF2 a = boolToF2 (!a) := by decide
      exact aux _
    | and =>
      have aux : ∀ a c : Bool, boolToF2 a * boolToF2 c = boolToF2 (a && c) := by decide
      exact aux _ _
    | or =>
      have aux : ∀ a c : Bool, 1+(1+boolToF2 a)*(1+boolToF2 c) =
          boolToF2 (a || c) := by decide
      exact aux _ _

def input (c : Coord b) : Tree b := .input (index b c)

def erase (i : Fin n) (j : Fin n) : BooleanFormula n :=
  if j = i then .const false else .input j

theorem erase_free (i : Fin n) (f : BooleanFormula n) :
    booleanFormulaDoesNotUseCoord (f.bind (erase i)) i := by
  unfold booleanFormulaDoesNotUseCoord
  induction f with
  | input j =>
    rw [Formula.input_bind, erase]
    split
    · simp [Formula.const,Boolean.signature]
    · simp_all
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.leafSizeIn_gate]
    exact Finset.sum_eq_zero fun j _ => ih j

theorem erase_size (i : Fin n) (f : BooleanFormula n) :
    (f.bind (erase i)).nodeCount = f.nodeCount := by
  induction f with
  | input j =>
    rw [Formula.input_bind, erase]
    split
    · rfl
    · rfl
  | gate op args ih => simp only [Formula.gate_bind, Formula.nodeCount_gate, ih]

@[simp] theorem nodes_const (a : Bool) :
    (Formula.const a : BooleanFormula n).nodeCount = 1 := by rfl
@[simp] theorem nodes_not (f : BooleanFormula n) : f.not.nodeCount = f.nodeCount + 1 := by
  simp [Formula.not, Boolean.signature]
@[simp] theorem nodes_and (f g : BooleanFormula n) :
    (f.and g).nodeCount = f.nodeCount + g.nodeCount + 1 := by
  simp [Formula.and, Boolean.signature, Fin.sum_univ_two]
@[simp] theorem nodes_or (f g : BooleanFormula n) :
    (f.or g).nodeCount = f.nodeCount + g.nodeCount + 1 := by
  simp [Formula.or, Boolean.signature, Fin.sum_univ_two]
theorem nodes_xor (f g : BooleanFormula n) :
    (f.xor g).nodeCount = 2*f.nodeCount + 2*g.nodeCount + 5 := by
  simp only [Formula.xor,nodes_not,nodes_and,nodes_or]
  omega

def allOf {α : Type} (f : α → BooleanFormula n) : List α → BooleanFormula n
  | [] => .const true
  | i :: l => (f i).and (allOf f l)

theorem eval_allOf {α : Type} (f : α → BooleanFormula n) (l : List α) (v : Cslib.BitString n) :
    (allOf f l).eval Boolean.interpretation v = true ↔
      ∀ i ∈ l, (f i).eval Boolean.interpretation v = true := by
  induction l <;> simp_all [allOf]

theorem nodes_allOf {α : Type} {f : α → BooleanFormula n} (l : List α) (k : ℕ)
    (h : ∀ i, (f i).nodeCount ≤ k) : (allOf f l).nodeCount ≤ (k+1)*l.length+1 := by
  induction l with
  | nil => simp [allOf]
  | cons i l ih =>
    simp only [allOf,nodes_and,List.length_cons,Nat.mul_succ]
    have := h i
    omega

def clockTest (b j : ℕ) (skip : Option (Fin b)) : Tree b :=
  allOf (fun k : Fin b => if some k = skip then .const true else
    if k.val < j then input (some (.inl k)) else (input (some (.inl k))).not)
    (List.finRange b)

theorem eval_clockTest (j : ℕ) (s : Option (Fin b)) (t : CubePoint (dim b)) :
    evalBooleanFormulaBool (clockTest b j s) t = true ↔
    ∀ k, some k ≠ s → clock (toPoint t) k = code b j k := by
  unfold clockTest evalBooleanFormulaBool
  rw [eval_allOf]
  apply forall_congr'
  intro k
  by_cases hs : some k = s
  · simp [hs]
  by_cases hk : k.val < j <;>
    simp [hs,hk,ColoredCube.code,clock,input,toPoint,cubePointToBitString]

theorem size_clock (j : ℕ) (s : Option (Fin b)) :
    (clockTest b j s).nodeCount ≤ 3*b+1 := by
  unfold clockTest
  apply le_trans (nodes_allOf _ 2 ?_)
  · simp
  intro i
  split_ifs <;> simp [input]


structure Boundaries (S : Schedule b) where
  F : ℕ → Tree b
  correct : ∀ j t, evalBooleanFormulaBool (F j) t = true ↔ S.P j (data (toPoint t))

variable {S : Schedule b}

def transverse (p : Boundaries S) (u : Option (Fin b)) : Tree b :=
  let j := (S.target.symm u).val
  (clockTest b j none).and ((p.F j).xor (p.F (j+1)))

def raw (p : Boundaries S) (e : Event b) : Tree b :=
  (input none).and (match e with
    | none => transverse p none
    | some none => .const false
    | some (some (.inl i)) => (p.F (i.val+1)).and (clockTest b i.val (some i))
    | some (some (.inr i)) => transverse p (some i))

theorem boolAnd (f g : BooleanFormula n) (t : CubePoint n) :
    evalBooleanFormulaBool (f.and g) t = true ↔
    evalBooleanFormulaBool f t = true ∧ evalBooleanFormulaBool g t = true :=
  Iff.of_eq (Bool.and_eq_true _ _)

theorem eval_transverse (p : Boundaries S) (u : Option (Fin b)) (t : CubePoint (dim b)) :
    evalBooleanFormulaBool (transverse p u) t = true ↔ side S u (toPoint t) := by
  have hx (f g : Tree b) : evalBooleanFormulaBool (f.xor g) t = true ↔
      ¬ (evalBooleanFormulaBool f t = true ↔ evalBooleanFormulaBool g t = true) := by
    unfold evalBooleanFormulaBool
    rw [Formula.eval_xor]
    cases f.eval Boolean.interpretation (cubePointToBitString t) <;>
      cases g.eval Boolean.interpretation (cubePointToBitString t) <;> decide
  simp [transverse, boolAnd, eval_clockTest, hx, p.correct, side, funext_iff]

theorem eval_raw (p : Boundaries S) (e : Event b) (t : CubePoint (dim b)) :
    evalBooleanFormulaBool (raw p e) t = true ↔ occurs S e (toPoint t) := by
  rw [raw.eq_def, boolAnd]
  unfold occurs
  apply and_congr Iff.rfl
  rcases e with _|(_|⟨i|i⟩)
  · exact eval_transverse p none t
  · exact iff_of_false Bool.false_ne_true id
  · simp [boolAnd,p.correct,eval_clockTest,ColoredCube.code]
  · exact eval_transverse p (some i) t

def palette (i : Fin 3) : F22 :=
  if i = 0 then colorVec10 else if i = 1 then colorVec01 else colorVec11

theorem palette_ne : ∀ i : Fin 3, palette i ≠ 0 := by decide
theorem palette_inj : Function.Injective palette := by
  have h : ∀ i j : Fin 3, palette i = palette j → i = j := by decide
  exact fun i j => h i j

def formula (p : Boundaries S) (e : CubeEventIndex (dim b)) : Tree b :=
  let f := raw p ((eventIndex b).symm e)
  match e with
  | some i => f.bind (erase i)
  | none => f

def rep (p : Boundaries S) : ColoredCubeRepresentation where
  n := dim b
  d e := palette (color ((eventIndex b).symm e))
  E := formula p

theorem eval_formula (p : Boundaries S) (e : CubeEventIndex (dim b)) (t : CubePoint (dim b)) :
    evalBooleanFormulaBool (formula p e) t = true ↔
      occurs S ((eventIndex b).symm e) (toPoint t) := by
  cases e with
  | none => exact eval_raw p none t
  | some i =>
    let v := Function.update t i (0 : ZMod 2)
    have he : (fun j => (erase i j).eval Boolean.interpretation (cubePointToBitString t)) =
        cubePointToBitString v := by
      funext j
      by_cases h : j = i
      · subst j; simp [erase,v,cubePointToBitString,f2ToBool]
      · simp [erase,v,cubePointToBitString,h]
    change ((raw p (some ((index b).symm i))).bind (erase i)).eval
      Boolean.interpretation (cubePointToBitString t) = true ↔ _
    rw [Formula.eval_bind, he]
    refine (eval_raw _ _ v).trans (independent S ((index b).symm i) ?_)
    intro j hj
    have hij : index b j ≠ i := fun h => hj ((index b).eq_symm_apply.mpr h)
    simp [toPoint, v, hij]

theorem occurs_iff (p : Boundaries S) (e : CubeEventIndex (dim b)) (t : CubePoint (dim b)) :
    CubeEventOccurs (rep p).E e t ↔ occurs S ((eventIndex b).symm e) (toPoint t) := by
  change evalBooleanFormula (formula p e) t = 1 ↔ _
  rw [eval_field, ← eval_formula]
  cases evalBooleanFormulaBool (formula p e) t <;> decide

theorem marked_iff (p : Boundaries S) (t : CubePoint (dim b)) :
    (rep p).IsMarkedPoint t ↔ occurs S none (toPoint t) := occurs_iff p none t

theorem wellFormed (p : Boundaries S) (hb : 0 < b) : (rep p).IsWellFormed := by
  refine ⟨show 2 ≤ b+b+1 by omega, fun _ => palette_ne _, fun i => erase_free i _,
    ?_, ?_⟩
  · intro e
    change evalBooleanFormula (formula p e) (cubeOrigin (dim b)) = 0
    rw [eval_field]
    have h : toPoint (cubeOrigin (dim b)) = fun _ => false := by
      funext i
      simp [toPoint,cubeOrigin,f2ToBool]
    have hn := mt (eval_formula p e (cubeOrigin (dim b))).mp
      (show ¬ occurs S _ (toPoint (cubeOrigin (dim b))) by rw [h]; apply origin)
    rw [Bool.eq_false_iff.mpr hn]; rfl
  · intro t
    change CubePoint (dim b) at t
    rcases zero_or_two S (toPoint t) with h|⟨x,y,hxy,hc,h⟩
    · exact .inl fun e he => h _ ((occurs_iff p e t).mp he)
    refine .inr ⟨eventIndex b x,eventIndex b y,(eventIndex b).injective.ne hxy, ?_, ?_⟩
    · change palette (color ((eventIndex b).symm _)) ≠ palette (color ((eventIndex b).symm _))
      apply palette_inj.ne
      simpa using hc
    intro e
    exact (occurs_iff p e t).trans ((h _).trans (or_congr
        (eventIndex b).symm_apply_eq (eventIndex b).symm_apply_eq))

theorem size_bound (p : Boundaries S) (k : ℕ) (hk : ∀ j, (p.F j).nodeCount ≤ k)
    (e : CubeEventIndex (dim b)) :
    booleanFormulaNodeCount ((rep p).E e) ≤ 3*b + 4*k + 9 := by
  have ht (u : Option (Fin b)) : (transverse p u).nodeCount ≤ 3*b + 4*k + 7 := by
    simp only [transverse,nodes_and,nodes_xor]
    have h₀ := size_clock (S.target.symm u).val none (b := b)
    have h₁ := hk (S.target.symm u).val
    have h₂ := hk ((S.target.symm u).val + 1)
    omega
  have hraw (a : Event b) : (raw p a).nodeCount ≤ 3*b + 4*k + 9 := by
    rcases a with _|(_|⟨i|i⟩) <;> simp only [raw,nodes_and,input,
      Formula.nodeCount_input,nodes_const]
    · have := ht none; omega
    · omega
    · have h₀ := size_clock i.val (some i)
      have := hk (i.val+1)
      omega
    · have := ht (some i); omega
  change (formula p e).nodeCount ≤ _
  cases e with
  | none => exact hraw none
  | some i => simp only [formula,erase_size]; apply hraw

end SmithOdd.CubeFormula
