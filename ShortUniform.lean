module

public import ShortReduction
public import SmithOdd.HubNetUniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

@[expose] public section

/-! Uniform signed AND networks for both lookups by generic Frontier circuit simulation.
The semantic lookups are the same as the paper's; gate order and constant folding
need not coincide with the Python compiler. -/
namespace SmithOdd.Short
open Undirected Pairing Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

def flagA (a : Input) (s : Name) :=
  let l := getL a s
  (opt1 a l == 1) || (opt2 a l == 1)

def flagT (a : Input) (s : Name) :=
  let l := getL a s
  (opt1 a l == 2) || (opt2 a l == 2)

def flagD (a : Input) (s : Name) := leaf a (getL a s)

def fit (a : Input) (s : Name) := (s ++ zeroVertex (width a)).take (width a)
def outL (a : Input) (s : Name) (x y : Bool) := fit a (joint (readL a (getL a s) x y))
def outR (a : Input) (t : Name) (c : Bool) := fit a (joint (readR (getR a t) c).2)

def leftOut (a : Input) (s : Name) :=
  checkL a s :: flagA a s :: flagT a s :: flagD a s ::
    (outL a s false false ++ (outL a s true false ++ outL a s false true))
def rightOut (a : Input) (s : Name) :=
  checkR a s :: (outR a s false ++ outR a s true)

def leftSize (a : Input) := 1 + width a + width a
def rightSize (a : Input) := 3 + width a + width a + width a
def leftCount (a : Input) := 4 + width a + width a + width a
def rightCount (a : Input) := 1 + width a + width a

abbrev LeftNet := Net.Uniform encKnown (fun z => leftSize z.val)
  (fun z => leftOut z.1.val z.2)
abbrev RightNet := Net.Uniform encKnown (fun z => rightSize z.val)
  (fun z => rightOut z.1.val z.2)

structure Networks where
  left : LeftNet
  right : RightNet

@[simp] theorem fit_length (a : Input) (s : Name) : (fit a s).length = width a := by
  simp [fit]

theorem fit_eq {a : Input} {s : Name} (h : s.length = width a) : fit a s = s :=
  List.take_left' h

@[simp] theorem leftOut_length (a : Input) (s : Name) : (leftOut a s).length = leftCount a := by
  simp [leftOut,outL,leftCount]; omega

@[simp] theorem rightOut_length (a : Input) (s : Name) : (rightOut a s).length = rightCount a := by
  simp [rightOut,outR,rightCount]; omega

abbrev encObj := encProd encBits encBits
abbrev encPoint := encProd encBool encObj
abbrev encColor := encProd encBool encBool

variable {α : Type} {enc : α ↪ List Bool}
    {a : α → Input} {s t : α → Name} {l : α → Point} {r : α → Obj} {x y : α → Bool}

private theorem band (hx : ComputableInPolyTime x enc encBool)
    (hy : ComputableInPolyTime y enc encBool) :
    ComputableInPolyTime (fun i => x i && y i) enc encBool := bool_and.comp (hx.prod hy)

private theorem bor (hx : ComputableInPolyTime x enc encBool)
    (hy : ComputableInPolyTime y enc encBool) :
    ComputableInPolyTime (fun i => x i || y i) enc encBool := bool_or.comp (hx.prod hy)

theorem joint_poly (hr : ComputableInPolyTime r enc encObj) :
    ComputableInPolyTime (fun i => joint (r i)) enc encBits := bitsAppend hr.fst' hr.snd'

theorem readR_poly (hr : ComputableInPolyTime r enc encObj) (c : Bool) :
    ComputableInPolyTime (fun i => readR (r i) c) enc encPoint :=
  (ComputableInPolyTime.const c).prod (ite' (.const c (encOut := encBool))
    (ite' (bitsWordLt hr.fst' hr.snd') hr (hr.snd'.prod hr.fst')) (hr.fst'.prod hr.fst'))

variable (ha : ComputableInPolyTime a enc encLeaf) (hs : ComputableInPolyTime s enc encBits)
include ha

theorem width_poly : ComputableInPolyTime (fun i => width (a i)) enc encUnary :=
  ha.fst'.unary_add' ha.fst'

theorem mask_poly (hx : ComputableInPolyTime x enc encBool)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun i => mask (a i) (x i) (t i)) enc encBits :=
  ite' hx ht (computableInPolyTime_zeroVertex_comp (width_poly ha))

theorem fit_poly (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun i => fit (a i) (t i)) enc encBits :=
  bitsTakeWithInput (bitsAppend ht (computableInPolyTime_zeroVertex_comp (width_poly ha))) (width_poly ha)

theorem formL_poly (hl : ComputableInPolyTime l enc encPoint) :
    ComputableInPolyTime (fun i => formL (a i) (l i)) enc encBits :=
  bitsCons hl.fst' (bitsAppend (mask_poly ha (bool_not.comp hl.fst') (joint_poly hl.snd'))
    (mask_poly ha hl.fst' (joint_poly hl.snd')))

theorem formR_poly (hx : ComputableInPolyTime x enc encBool)
    (hy : ComputableInPolyTime y enc encBool) (hr : ComputableInPolyTime r enc encObj) :
    ComputableInPolyTime (fun i => formR (a i) (x i,y i) (r i)) enc encBits := by
  have hz := band (bool_not.comp hx) (bool_not.comp hy)
  have hw := joint_poly hr
  exact bitsCons hx (bitsCons hy (bitsCons hz (bitsAppend (mask_poly ha hz hw)
    (bitsAppend (mask_poly ha hx hw) (mask_poly ha hy hw)))))

theorem peel_poly (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun i => peel (a i) (t i)) enc encObj :=
  (Book.lo_poly ha ht).prod (Book.hi_poly ha ht)

theorem tag_poly (hr : ComputableInPolyTime r enc encObj) :
    ComputableInPolyTime (fun i => actual (a i) (r i)) enc encColor := by
  have hd := bitsWordLt hr.snd' hr.fst'
  have hb := Book.rank_poly ha hr.fst' hr.snd'
  have he := Book.rank_poly ha hr.snd' hr.fst'
  have ho := bitsWordLt (Book.neighbor_poly ha hr.fst' false) hr.fst'
  have h1 := band hb (bor (bool_not.comp hd) (bool_not.comp he))
  have h2 := band hd (bor (bool_not.comp hb) (band he (bool_not.comp ho)))
  have heq : ∀ d b e o, encode (Dart.color d b e o) =
      ((b && (!d || !e)),(d && (!b || (e && !o)))) := by decide
  simp only [actual,tag,heq]
  exact h1.prod h2

theorem validL_poly (hl : ComputableInPolyTime l enc encPoint) :
    ComputableInPolyTime (fun i => validL (a i) (l i)) enc encBool := by
  have hu := hl.snd'.fst'
  have hv := hl.snd'.snd'
  have hh : ∀ u v : Name, (u == v) = decide (u = v) := by intro u v; rw [Bool.eq_iff_iff]; simp
  simp only [validL,hh]
  exact ite' hl.fst' (Book.edge_poly ha hu hv) (band (Book.alive_poly ha hu) (hu.decide_eq' hv))

theorem leaf_poly (hl : ComputableInPolyTime l enc encPoint) :
    ComputableInPolyTime (fun i => leaf (a i) (l i)) enc encBool :=
  band (bool_not.comp hl.fst')
    ((computableInPolyTime_hasOddDegree Book.fst_poly Book.snd_poly).comp (ha.prod hl.snd'.fst'))

theorem first_poly (hl : ComputableInPolyTime l enc encPoint) :
    ComputableInPolyTime (fun i => first (a i) (l i)) enc encObj :=
  ite' hl.fst' hl.snd' (hl.snd'.fst'.prod (Book.neighbor_poly ha hl.snd'.fst' false))

theorem second_poly (hl : ComputableInPolyTime l enc encPoint) :
    ComputableInPolyTime (fun i => second (a i) (l i)) enc encObj :=
  ite' hl.fst' (hl.snd'.snd'.prod hl.snd'.fst')
    (hl.snd'.fst'.prod (Book.neighbor_poly ha hl.snd'.fst' true))

theorem opt2_poly (hl : ComputableInPolyTime l enc encPoint) :
    ComputableInPolyTime (fun i => encode (opt2 (a i) (l i))) enc encColor := by
  simp only [opt2,apply_ite encode]
  exact ite' (leaf_poly ha hl) (.const _) (tag_poly ha (second_poly ha hl))

include hs
theorem getL_poly : ComputableInPolyTime (fun i => getL (a i) (s i)) enc encPoint := by
  have hw := bitsDropWithInput hs (.const 1)
  have hc := bitsGetDWithInput hs (.const 0) false
  exact hc.prod (peel_poly ha (ite' hc (bitsDropWithInput hw (width_poly ha))
    (bitsTakeWithInput hw (width_poly ha))))

theorem getR_poly : ComputableInPolyTime (fun i => getR (a i) (s i)) enc encObj := by
  have hw := bitsDropWithInput hs (.const 3)
  have hu := bitsDropWithInput hw (width_poly ha)
  exact peel_poly ha (ite' (bitsGetDWithInput hs (.const 0) false) (bitsTakeWithInput hu (width_poly ha))
    (ite' (bitsGetDWithInput hs (.const 1) false) (bitsDropWithInput hu (width_poly ha))
      (bitsTakeWithInput hw (width_poly ha))))

theorem checkL_poly : ComputableInPolyTime (fun i => checkL (a i) (s i)) enc encBool := by
  have hh : ∀ u v : Name, (u == v) = decide (u = v) := by intro u v; rw [Bool.eq_iff_iff]; simp
  simp only [checkL,hh]
  have hl := getL_poly ha hs
  exact band (validL_poly ha hl) (hs.decide_eq' (formL_poly ha hl))

theorem checkR_poly : ComputableInPolyTime (fun i => checkR (a i) (s i)) enc encBool := by
  have hh : ∀ u v : Name, (u == v) = decide (u = v) := by intro u v; rw [Bool.eq_iff_iff]; simp
  simp only [checkR,hh]
  have hr := getR_poly ha hs
  have hc := tag_poly ha hr
  exact band (Book.adj_poly ha hr.fst' hr.snd') (hs.decide_eq' (formR_poly ha hc.fst' hc.snd' hr))

theorem outL_poly (x y : Bool) :
    ComputableInPolyTime (fun i => outL (a i) (s i) x y) enc encBits := by
  have hl := getL_poly ha hs
  have hf := first_poly ha hl
  have hc := tag_poly ha hf
  have hcodes : ComputableInPolyTime (fun i => Dart.codes (opt1 (a i) (getL (a i) (s i))) x y)
      enc encBool := by
    have heq : ∀ i : Fin 3, Dart.codes i x y =
        (decide ((encode i).1 = x) && decide ((encode i).2 = y)) := by
      revert x y; decide
    simp only [heq]
    exact band (hc.fst'.decide_eq' (.const x)) (hc.snd'.decide_eq' (.const y))
  exact fit_poly ha (joint_poly (ite' hcodes hf (second_poly ha hl)))

theorem outR_poly (c : Bool) :
    ComputableInPolyTime (fun i => outR (a i) (s i) c) enc encBits :=
  fit_poly ha (joint_poly (readR_poly (getR_poly ha hs) c).snd')


omit ha hs in
theorem leftOut_poly : ComputableInPolyTime (fun z : Known × Name => leftOut z.1.val z.2)
    (encProd encKnown encBits) encBits := by
  have ha := Book.val_poly.comp (.fst encKnown encBits)
  have hs := ComputableInPolyTime.snd encKnown encBits
  have hl := getL_poly ha hs
  have hu := tag_poly ha (first_poly ha hl)
  have hv := opt2_poly ha hl
  have ha' := bor hu.fst' hv.fst'
  have ht := bor hu.snd' hv.snd'
  have row := outL_poly ha hs
  exact bitsCons (checkL_poly ha hs) (bitsCons ha' (bitsCons ht
    (bitsCons (leaf_poly ha hl) (bitsAppend (row false false)
      (bitsAppend (row true false) (row false true))))))

omit ha hs in
theorem rightOut_poly : ComputableInPolyTime (fun z : Known × Name => rightOut z.1.val z.2)
    (encProd encKnown encBits) encBits := by
  have ha := Book.val_poly.comp (.fst encKnown encBits)
  have hs := ComputableInPolyTime.snd encKnown encBits
  have row := outR_poly ha hs
  exact bitsCons (checkR_poly ha hs) (bitsAppend (row false) (row true))

omit ha hs in
theorem uniform : Nonempty Networks := by
  have d := width_poly Book.val_poly
  have hl : ComputableInPolyTime (fun z : Known => leftSize z.val) encKnown encUnary :=
    ((ComputableInPolyTime.const 1).unary_add' d).unary_add' d
  have hr : ComputableInPolyTime (fun z : Known => rightSize z.val) encKnown encUnary :=
    (((ComputableInPolyTime.const 3).unary_add' d).unary_add' d).unary_add' d
  have hc : ComputableInPolyTime (fun z : Known => leftCount z.val) encKnown encUnary :=
    (((ComputableInPolyTime.const 4).unary_add' d).unary_add' d).unary_add' d
  obtain ⟨U⟩ := Net.uniform hl hc leftOut_poly (fun _ _ _ => leftOut_length _ _)
  obtain ⟨V⟩ := Net.uniform hr hl rightOut_poly (fun _ _ _ => rightOut_length _ _)
  exact ⟨⟨U,V⟩⟩

end SmithOdd.Short
