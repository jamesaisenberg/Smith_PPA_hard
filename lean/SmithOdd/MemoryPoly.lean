module
public import SmithOdd.Memory
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives


/-! Runtime of the word family and its input map. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Tape Pairing Double Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {src : β ↪ List Bool}

/-- A large binary index does not require a long unary tape. -/
theorem getBinary {L : α → List β} {k : α → ℕ}
    (hl : ComputableInPolyTime L enc (encList src))
    (hk : ComputableInPolyTime k enc encNat) (v : β) :
    ComputableInPolyTime (fun x => (L x).getD (k x) v) enc src := by
  have he (A : List β) (i : ℕ) : A.getD i v = A.getD (min A.length i) v := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    by_cases h : i < A.length
    · rw [min_eq_right h.le]
    · simp [min_eq_left (Nat.le_of_not_lt h),List.getElem?_eq_none (Nat.le_of_not_lt h)]
  simp_rw [he (L _) (k _)]
  exact listGetDWithInput hl (((length_list src).comp hl).binary_min_unary' hk) v

namespace Memory

structure Poly (enc : α ↪ List Bool) (M : α → Memory) : Prop where
  root : Word.Poly enc (fun x => (M x).root)
  children : ComputableInPolyTime (fun x => (M x).children) enc encTour
  fixed : ComputableInPolyTime (fun x => (M x).fixed) enc encEdgeList
  occ : ComputableInPolyTime (fun z : α × ℕ => (M z.1).occ z.2) (encProd enc encNat) encTour
  mode : ComputableInPolyTime (fun z : (α × ℕ) × ℕ => (M z.1.1).mode z.1.2 z.2)
    (encProd (encProd enc encNat) encNat) Store.encMode

variable {M : α → Memory}

theorem Poly.dir (h : Poly enc M) :
    Store.ModePoly (encProd enc encNat) (fun z : α × ℕ => (M z.1).dir z.2) :=
  h.mode.comp ((ComputableInPolyTime.fst _ _).prod
    (getBinary (h.occ.comp (.fst _ _)) (.snd _ _) 0))

theorem Poly.input (h : Poly enc M) :
    Names (encProd enc encNat) (fun z : α × ℕ => (M z.1).input z.2) := by
  have hi := (ComputableInPolyTime.snd (encProd enc encNat) encNat).binary_sub' (.const 2)
  exact (getBinary (h.occ.comp (.fst _ _)) (hi.binary_div' (.const 6)) 0).binary_add'
    (hi.binary_mod' (.const 6))

theorem Poly.words (h : Poly enc M) :
    Word.Poly (encProd enc encNat) (fun z : α × ℕ => (M z.1).word z.2) := by
  have hx := ComputableInPolyTime.fst enc encNat
  have hv : ComputableInPolyTime (fun z : α × ℕ => decide (z.2 ∈ (M z.1).children))
      (encProd enc encNat) encBool := by
    have hc := h.children.comp hx
    simp only [← List.contains_eq_mem]; fun_prop
  have hn := (length_list encNat).comp h.occ
  have hc := Store.program_poly hn h.dir
  have hw := Store.init_poly hn
  have he (z : α × ℕ) : ((M z.1).word z.2).W =
      if z.2 ∈ (M z.1).children then Store.init ((M z.1).occ z.2).length
      else (M z.1).root.W := by unfold word; split <;> rfl
  have hf (z : α × ℕ) : ((M z.1).word z.2).first =
      if z.2 ∈ (M z.1).children then front (Store.program ((M z.1).occ z.2).length ((M z.1).dir z.2))
      else (M z.1).root.first := by unfold word; split <;> rfl
  have hg (z : α × ℕ) : ((M z.1).word z.2).cmds =
      if z.2 ∈ (M z.1).children then Pairing.interior (Store.program ((M z.1).occ z.2).length ((M z.1).dir z.2))
      else (M z.1).root.cmds := by unfold word; split <;> rfl
  constructor
  · simp_rw [he]; exact ite_decide hv hw (h.root.initial.comp hx)
  · simp_rw [hf]; exact ite_decide hv (listGetDWithInput hc (.const 0) (0,0)) (h.root.first.comp hx)
  · simp_rw [hg]; refine ite_decide hv ?_ (h.root.cmds.comp hx)
    unfold Pairing.interior; fun_prop

theorem Poly.scheme (h : Poly enc M) : Scheme.Poly enc (fun x => (M x).scheme) :=
  ⟨h.children,h.words,h.fixed,h.input⟩

theorem Poly.build (h : Poly enc M) :
    Collection.Poly enc (fun x => (M x).scheme.build) := h.scheme.build

end Memory
end SmithOdd.Hub
