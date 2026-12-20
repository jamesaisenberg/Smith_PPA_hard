module
public import SmithOdd.Placement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Uniform cost of placing a family of words on the hub. -/
@[expose] public section
namespace SmithOdd.Hub
open Double Pairing Network Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
variable {α : Type} {enc : α ↪ List Bool}

theorem Word.Poly.n {w : α → Word} (h : Word.Poly enc w) :
    ComputableInPolyTime (fun x => (w x).n) enc encUnary := by
  have e (x : α) : (w x).n = 2 * (w x).W.length := by
    simpa [ends_length] using (w x).initial.length_eq.symm
  simp_rw [e]
  exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
    ((length_list encPair).comp h.initial))

namespace Scheme

structure Poly (enc : α ↪ List Bool) (D : α → Scheme) : Prop where
  children : ComputableInPolyTime (fun x => (D x).children) enc encTour
  words : Word.Poly (encProd enc encNat) (fun z : α × ℕ => (D z.1).word z.2)
  fixed : ComputableInPolyTime (fun x => (D x).fixed) enc encEdgeList
  input : Names (encProd enc encNat) (fun z : α × ℕ => (D z.1).input z.2)

variable {D : α → Scheme}

theorem Poly.shape (h : Scheme.Poly enc D) :
    Shape.Poly enc (fun x => (D x).shape) := ⟨h.children,h.words.size⟩

theorem data_poly {k : α → ℕ} (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => data (k x)) enc encNat :=
  ite_decide (hk.decide_eq' (.const 0)) (.const 0)
    (((ComputableInPolyTime.const 8).binary_mul' hk).binary_add' (.const 3))

theorem Poly.loc (h : Scheme.Poly enc D) :
    Names (encProd enc encNat) (fun z : α × ℕ => (D z.1).loc z.2) := by
  have hx := (ComputableInPolyTime.fst (encProd enc encNat) encNat).fst'
  have hi := (ComputableInPolyTime.fst (encProd enc encNat) encNat).snd'
  have hk := ComputableInPolyTime.snd (encProd enc encNat) encNat
  have hc := h.children.comp hx
  have ht : ComputableInPolyTime (fun z : (α × ℕ) × ℕ =>
      decide (z.1.2 = 0) && (D z.1.1).children.contains z.2)
      (encProd (encProd enc encNat) encNat) encBool := by fun_prop
  have hd : ComputableInPolyTime (fun z : (α × ℕ) × ℕ =>
      decide (z.1.2 = 0 ∧ z.2 ∈ (D z.1.1).children))
      (encProd (encProd enc encNat) encNat) encBool := by
    simpa [List.contains_eq_mem,Function.comp_def] using ht
  exact ite_decide hd (((ComputableInPolyTime.const 8).binary_mul' hk).binary_add' (.const 5))
    (h.shape.sized.pos hx hi hk)

theorem Poly.name (h : Scheme.Poly enc D) :
    Names (encProd enc encNat) (fun z : α × ℕ => (D z.1).name z.2) := by
  have hx := (ComputableInPolyTime.fst (encProd enc encNat) encNat).fst'
  have hi := (ComputableInPolyTime.fst (encProd enc encNat) encNat).snd'
  have hk := ComputableInPolyTime.snd (encProd enc encNat) encNat
  exact ite_decide (hk.decide_eq' (.const 0))
    (ite_decide (hi.decide_eq' (.const 0)) (.const 0) (h.shape.sized.pos hx (.const 0) hi))
    (ite_decide (hi.decide_eq' (.const 0))
      (((ComputableInPolyTime.const 8).binary_mul' hk).binary_add' (.const 1))
      (ite_decide (hk.decide_eq' (.const 1))
        (((ComputableInPolyTime.const 8).binary_mul' hi).binary_add' (.const 7))
        (data_poly h.input)))

theorem Poly.bridges (h : Scheme.Poly enc D) :
    ComputableInPolyTime (fun x => (D x).build.bridges) enc encEdgeList := by
  have hr := (listTail encNat).comp (enumerate
    (h.words.n.comp (ComputableInPolyTime.id'.prod (.const 0))))
  have hb := ((ComputableInPolyTime.const 8).binary_mul'
    (ComputableInPolyTime.id' (encIn := encNat)))
  exact (((ComputableInPolyTime.map ((hb.binary_add' (.const 1)).prod
    (data_poly .id'))).comp hr).listAppend'
      ((ComputableInPolyTime.map ((hb.binary_add' (.const 5)).prod
        (hb.binary_add' (.const 7)))).comp h.children))

theorem Poly.build (h : Scheme.Poly enc D) :
    Collection.Poly enc (fun x => (D x).build) :=
  ⟨h.shape,h.words,h.loc,h.name,rename_poly (b := fun _ => data)
    (data_poly (.snd _ _)) h.fixed,h.bridges⟩

end Scheme
end SmithOdd.Hub
