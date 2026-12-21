module
public import SmithOdd.HubInverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! A uniform generator of state-dependent pivot instructions. A command
may name a wire directly, or request the current partner of one endpoint
in either orientation. Resolution, including on malformed input, is
polynomial in the original word and matching encodings. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Op := (Bool × Bool) × Wire
abbrev Script := List Op
abbrev encOp := encProd (encProd encBool encBool) Hub.encPair
abbrev encScript := encList encOp
abbrev encState := encProd encEdgeList encEdgeList

def plain (e : Wire) : Op := ((false,false),e)

def fromLabel (x : ℕ) : Op := ((false,true),(x,x))

def toLabel (x : ℕ) : Op := ((true,false),(x,x))

def resolve (W : Wiring) (op : Op) : Wire :=
  (if op.1.1 then partner op.2.1 W else op.2.1, if op.1.2 then partner op.2.2 W else op.2.2)

def push (s : Wiring × Wiring) (op : Op) : Wiring × Wiring :=
  let c := resolve s.1 op
  (step s.1 c, c :: s.2)

def compile (W : Wiring) (S : Script) := (S.foldl push (W,[])).2.reverse

theorem fold_spec (W : Wiring) (S : Script) (A : Wiring) :
    S.foldl push (W,A) = ((compile W S).foldl step W,(compile W S).reverse ++ A) := by
  induction S generalizing W A with
  | nil => simp [compile]
  | cons op S ih =>
    have he : compile W (op :: S) = resolve W op :: compile (step W (resolve W op)) S := by
      unfold compile at *
      rw [List.foldl_cons,push,ih]
      simp
    rw [he,List.foldl_cons,push,ih]
    simp

@[simp] theorem compile_nil (W : Wiring) : compile W [] = [] := rfl

theorem compile_cons (W : Wiring) (op : Op) (S : Script) :
    compile W (op :: S) = resolve W op :: compile (step W (resolve W op)) S := by
  unfold compile
  rw [List.foldl_cons,push,fold_spec]
  simp [compile]

theorem compile_append (W : Wiring) (S T : Script) :
    compile W (S ++ T) = compile W S ++ compile ((compile W S).foldl step W) T := by
  conv => lhs; unfold compile; rw [List.foldl_append,fold_spec,fold_spec]
  simp

@[simp] theorem compile_map (W cmds : Wiring) : compile W (cmds.map plain) = cmds := by
  induction cmds generalizing W with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,compile_cons,ih]; rfl

@[simp] theorem compile_length (W : Wiring) (S : Script) : (compile W S).length = S.length := by
  induction S generalizing W with
  | nil => rfl
  | cons c cs ih => rw [compile_cons,List.length_cons,List.length_cons,ih]

theorem push_poly : ComputableInPolyTime (fun z : (Wiring × Wiring) × Op => push z.1 z.2)
    (encProd encState encOp) encState := by
  have hc : ComputableInPolyTime (fun z : (Wiring × Wiring) × Op => resolve z.1.1 z.2)
      (encProd encState encOp) Hub.encPair := by
    unfold resolve
    fun_prop
  have hs := ComputableInPolyTime.fst encState encOp
  exact (step_poly.comp (hs.fst'.prod hc)).prod (by fun_prop)

def Small (k : ℕ) (W : Wiring) : Prop := ∀ i ∈ ends W, (encNat i).length ≤ k

theorem op_size (S : Script) {op : Op} (ho : op ∈ S) :
    (encNat op.2.1).length ≤ (encScript S).length ∧
    (encNat op.2.2).length ≤ (encScript S).length := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ho
  simp only [encScript,encList_append,encList_cons,List.length_append,length_delimit,
    encOp,Hub.encPair,length_encProd]
  omega

theorem resolve_small {k : ℕ} {W : Wiring} {op : Op} (hw : Small k W)
    (h1 : (encNat op.2.1).length ≤ k) (h2 : (encNat op.2.2).length ≤ k) :
    (encNat (resolve W op).1).length ≤ k ∧ (encNat (resolve W op).2).length ≤ k := by
  have aux (b : Bool) (i : ℕ) (hi : (encNat i).length ≤ k) :
      (encNat (if b then partner i W else i)).length ≤ k := by
    split
    · by_cases hh : i ∈ ends W
      · exact hw _ (endpoints (partner_mem hh)).2
      · rw [(absent hh).2]; exact hi
    · exact hi
  exact ⟨aux _ _ h1,aux _ _ h2⟩

theorem small_bound {k n : ℕ} {W : Wiring} (hw : Small k W) (hl : W.length ≤ n) :
    (encEdgeList W).length ≤ n * (2 * (2*k+1+k)+1) := by
  apply length_encList_le_mul Hub.encPair hl
  rintro ⟨i,j⟩ he
  have h1 := hw i (List.mem_flatMap.mpr ⟨_,he,by simp⟩)
  have h2 := hw j (List.mem_flatMap.mpr ⟨_,he,by simp⟩)
  simp only [Hub.encPair,length_encProd]
  omega

variable {α : Type} {enc : α ↪ List Bool} {W : α → Wiring} {S : α → Script}

theorem fold_poly (hw : ComputableInPolyTime W enc encEdgeList)
    (hs : ComputableInPolyTime S enc encScript) :
    ComputableInPolyTime (fun x => (S x).foldl push (W x,[])) enc encState := by
  let cap := fun x => (encEdgeList (W x)).length + (encScript (S x)).length
  have hcap : PolyBounded (fun x => (enc x).length) cap :=
    hw.polyBounded_length.add hs.polyBounded_length
  have size := (hcap.add hcap).mul (((PolyBounded.const 2).mul
    ((((PolyBounded.const 2).mul hcap).add (.const 1)).add hcap)).add (.const 1))
  refine (foldl_spec (step := push) hs (hw.prod (.const [])) push_poly
    (fun x l s => Small (cap x) s.1 ∧ Small (cap x) s.2 ∧
      s.1.length ≤ (W x).length + 2*l.length ∧ s.2.length = l.length) ?_ ?_
    ((((PolyBounded.const 2).mul size).add (.const 1)).add size) ?_).1
  · intro x
    refine ⟨fun i hi => (wire_length _ _ hi).trans (Nat.le_add_right _ _),?_,by simp,rfl⟩
    simp [Small,ends]
  · rintro x l ⟨V,A⟩ op hp ⟨hv,ha,hl,hl'⟩
    have ho := op_size (S x) (op := op) (hp.subset (by simp))
    obtain ⟨h1,h2⟩ := resolve_small (op := op) hv (ho.1.trans (Nat.le_add_left _ _))
      (ho.2.trans (Nat.le_add_left _ _))
    obtain ⟨h3,h4⟩ := step_growth V (resolve V op)
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have hh := h4 hi
      simp only [List.mem_cons] at hh
      rcases hh with rfl|rfl|rfl|hh
      · exact Nat.zero_le _
      · exact h1
      · exact h2
      · exact hv _ hh
    · intro i hi
      change i ∈ (resolve V op).1 :: (resolve V op).2 :: ends A at hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl|rfl|hh
      · exact h1
      · exact h2
      · exact ha _ hh
    · simp only [push,List.length_append,List.length_singleton] at hl ⊢
      omega
    · simp [push,hl']
  · rintro x l ⟨V,A⟩ hp ⟨hv,ha,hl,hl'⟩
    have h1 : (W x).length ≤ (encEdgeList (W x)).length := length_le_length_encList _ _
    have h2 : (S x).length ≤ (encScript (S x)).length := length_le_length_encList _ _
    have h3 := hp.length_le
    simp only [length_encProd]
    change A.length = _ at hl'
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (small_bound hv (by unfold cap; omega))) 1) (small_bound ha (by unfold cap; omega))

theorem compile_poly (hw : ComputableInPolyTime W enc encEdgeList)
    (hs : ComputableInPolyTime S enc encScript) :
    ComputableInPolyTime (fun x => compile (W x) (S x)) enc encEdgeList := by
  have hh := (fold_poly hw hs).snd'
  unfold compile
  fun_prop

end SmithOdd.Pairing.Schedule
