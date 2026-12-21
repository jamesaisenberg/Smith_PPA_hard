module
public import SmithOdd.LeafTables
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Uniform costs for field access and checking the encoded subdivision. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}
  {a : α → Input} {u v : α → Name} {x y : α → Bool}

theorem val_poly : ComputableInPolyTime (fun a : Known => a.val) encKnown encLeaf :=
  (ComputableInPolyTime.id' (encIn := encKnown)).of_enc_eq (fun _ => rfl)

theorem size_poly (h : ComputableInPolyTime a enc encLeaf) :
    ComputableInPolyTime (fun i => size (a i)) enc encUnary :=
  (h.fst'.unary_add' h.fst').unary_add' (.const 3)

theorem fst_poly : ComputableInPolyTime fstN (encProd encLeaf encBits) encBits := by
  unfold fstN; fun_prop

theorem snd_poly : ComputableInPolyTime sndN (encProd encLeaf encBits) encBits := by
  unfold sndN; fun_prop

theorem adj_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun i => adj (a i) (u i) (v i)) enc encBool := by
  have h1 := fst_poly.comp (ha.prod hu)
  have h2 := snd_poly.comp (ha.prod hu)
  have h3 := fst_poly.comp (ha.prod hv)
  have h4 := snd_poly.comp (ha.prod hv)
  simp only [Function.comp_def] at h1 h2 h3 h4
  unfold adj undirectedEdge
  fun_prop

theorem rank_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun i => rank (a i) (u i) (v i)) enc encBool := by
  have h := fst_poly.comp (ha.prod hu)
  have he := adj_poly ha hu h
  simp only [Function.comp_def] at h he
  unfold rank; fun_prop

theorem pack_poly (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (t : Name) :
    ComputableInPolyTime (fun i => pack (u i) (v i) t) enc encBits :=
  bitsAppend hu (bitsAppend hv (.const _))

theorem activeL_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => activeL (a i) (u i)) enc encBits := by
  have h := bitsDropWithInput hu (.const 1)
  exact ite' (bitsGetDWithInput hu (.const 0) false) (bitsDropWithInput h (size_poly ha))
    (bitsTakeWithInput h (size_poly ha))

theorem activeR_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => activeR (a i) (u i)) enc encBits := by
  have h := bitsDropWithInput hu (.const 3)
  have k := bitsDropWithInput h (size_poly ha)
  exact ite' (bitsGetDWithInput hu (.const 0) false) (bitsTakeWithInput k (size_poly ha))
    (ite' (bitsGetDWithInput hu (.const 1) false) (bitsDropWithInput k (size_poly ha))
      (bitsTakeWithInput h (size_poly ha)))

theorem lo_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => lo (a i) (u i)) enc encBits :=
  bitsTakeWithInput hu ha.fst'

theorem hi_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => hi (a i) (u i)) enc encBits :=
  bitsTakeWithInput (bitsDropWithInput hu ha.fst') ha.fst'

theorem tag_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => tag (a i) (u i)) enc encBits :=
  bitsDropWithInput (bitsDropWithInput hu ha.fst') ha.fst'

theorem slot_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hx : ComputableInPolyTime x enc encBool) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => slot (a i) (x i) (u i)) enc encBits :=
  ite' hx hu (computableInPolyTime_zeroVertex_comp (size_poly ha))

theorem leftForm_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hx : ComputableInPolyTime x enc encBool) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => leftForm (a i) (x i) (u i)) enc encBits :=
  bitsCons hx (bitsAppend (slot_poly ha (bool_not.comp hx) hu) (slot_poly ha hx hu))

theorem rightForm_poly (ha : ComputableInPolyTime a enc encLeaf)
    (hx : ComputableInPolyTime x enc encBool) (hy : ComputableInPolyTime y enc encBool)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun i => rightForm (a i) (x i) (y i) (u i)) enc encBits := by
  have ht : ComputableInPolyTime (fun i => third (x i) (y i)) enc encBool := by
    unfold third; fun_prop
  exact bitsCons hx (bitsCons hy (bitsCons ht (bitsAppend (slot_poly ha ht hu)
    (bitsAppend (slot_poly ha hx hu) (slot_poly ha hy hu)))))

end SmithOdd.Undirected.Book
