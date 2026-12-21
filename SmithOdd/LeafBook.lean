module
public import SmithOdd.LeafLookupPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Two polynomially uniform gate networks. The right record has three
name fields. A third enable bit is computed as the conjunction of the
two negated color bits. Both halves can now copy through two-input gates. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Pairing

def fit (a : Input) (w : Name) := (w ++ zeroVertex (size a)).take (size a)
def leftOut (a : Input) (s : Name) :=
  checkL a s :: flagA a s :: flagT a s :: leaf a s ::
    (fit a (forward a s false false) ++
      (fit a (forward a s true false) ++ fit a (forward a s false true)))
def rightOut (a : Input) (s : Name) :=
  checkR a s :: (fit a (backward a s false) ++ fit a (backward a s true))

def leftCount (a : Input) := 4 + size a + size a + size a
def rightCount (a : Input) := 1 + size a + size a

abbrev LeftNet := Net.Uniform encKnown (fun a => leftWidth a.val)
  (fun z => leftOut z.1.val z.2)
abbrev RightNet := Net.Uniform encKnown (fun a => rightWidth a.val)
  (fun z => rightOut z.1.val z.2)

structure Books where
  left : LeftNet
  right : RightNet

@[simp] theorem fit_length (a : Input) (w : Name) : (fit a w).length = size a := by
  simp [fit]

theorem fit_eq {a : Input} {w : Name} (h : w.length = size a) : fit a w = w :=
  List.take_left' h

@[simp] theorem leftOut_length (a : Input) (s : Name) : (leftOut a s).length = leftCount a := by
  simp [leftOut,leftCount]; omega

@[simp] theorem rightOut_length (a : Input) (s : Name) : (rightOut a s).length = rightCount a := by
  simp [rightOut,rightCount]; omega

theorem fit_poly {α : Type} {enc : α ↪ List Bool} {a : α → Input} {w : α → Name}
    (ha : ComputableInPolyTime a enc encLeaf) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => fit (a x) (w x)) enc encBits :=
  bitsTakeWithInput (bitsAppend hw (computableInPolyTime_zeroVertex_comp (size_poly ha))) (size_poly ha)

theorem leftOut_poly : ComputableInPolyTime (fun z : Known × Name => leftOut z.1.val z.2)
    (encProd encKnown encBits) encBits := by
  have ha := val_poly.comp (.fst encKnown encBits)
  have hs := ComputableInPolyTime.snd encKnown encBits
  have row (x y : Bool) := fit_poly ha (forward_poly ha hs x y)
  exact bitsCons (checkL_poly ha hs) (bitsCons (A_poly ha hs) (bitsCons (T_poly ha hs)
    (bitsCons (leaf_poly ha hs) (bitsAppend (row false false)
      (bitsAppend (row true false) (row false true))))))

theorem rightOut_poly : ComputableInPolyTime (fun z : Known × Name => rightOut z.1.val z.2)
    (encProd encKnown encBits) encBits := by
  have ha := val_poly.comp (.fst encKnown encBits)
  have hs := ComputableInPolyTime.snd encKnown encBits
  have row (c : Bool) := fit_poly ha (backward_poly ha hs c)
  exact bitsCons (checkR_poly ha hs) (bitsAppend (row false) (row true))

theorem field_poly : ComputableInPolyTime (fun z : Known => size z.val) encKnown encUnary :=
  size_poly val_poly

theorem leftWidth_poly : ComputableInPolyTime (fun z : Known => leftWidth z.val) encKnown encUnary :=
  ((ComputableInPolyTime.const 1).unary_add' field_poly).unary_add' field_poly

theorem rightWidth_poly : ComputableInPolyTime (fun z : Known => rightWidth z.val) encKnown encUnary :=
  (((ComputableInPolyTime.const 3).unary_add' field_poly).unary_add' field_poly).unary_add' field_poly

theorem uniform : Nonempty Books := by
  have hl : ComputableInPolyTime (fun z : Known => leftCount z.val) encKnown encUnary :=
    (((ComputableInPolyTime.const 4).unary_add' field_poly).unary_add' field_poly).unary_add' field_poly
  have hr : ComputableInPolyTime (fun z : Known => rightCount z.val) encKnown encUnary :=
    leftWidth_poly
  obtain ⟨U⟩ := Net.uniform leftWidth_poly hl leftOut_poly (fun _ _ _ => leftOut_length _ _)
  obtain ⟨V⟩ := Net.uniform rightWidth_poly hr rightOut_poly (fun _ _ _ => rightOut_length _ _)
  exact ⟨⟨U,V⟩⟩

end SmithOdd.Undirected.Book
