module
public import SmithOdd.Splice
public import SmithOdd.HubProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Runtime of splicing under Frontier's binary encodings. Even malformed
inputs never increase the wire count or introduce a new vertex label. -/
@[expose] public section
namespace SmithOdd.Pairing

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Double Network

variable {α : Type} {enc : α ↪ List Bool}

def seek (u : ℕ) (W : Wiring) : ℕ :=
  ((W.filter (fun e => decide (e.1 = u) || decide (e.2 = u))).map
    (fun e => if u = e.1 then e.2 else e.1)).getD 0 u

theorem seek_eq (u : ℕ) (W : Wiring) : seek u W = partner u W := by
  induction W with
  | nil => simp [seek,partner]
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    unfold seek at *
    rw [partner,List.filter_cons]
    by_cases hx : u = x
    · simp [hx]
    by_cases hy : u = y
    · simp [hy]
    · simpa [Ne.symm hx,hx,Ne.symm hy,hy] using ih

@[fun_prop] theorem partner_poly {i : α → ℕ} {w : α → Wiring}
    (hi : ComputableInPolyTime i enc encNat) (hw : ComputableInPolyTime w enc encEdgeList) :
    ComputableInPolyTime (fun x => partner (i x) (w x)) enc encNat := by
  simp only [← seek_eq]
  unfold seek
  have hg (l : List ℕ) (u : ℕ) : l.getD 0 u = (l ++ [u]).getD 0 0 := by cases l <;> rfl
  simp_rw [show ∀ (l : List ℕ) (x : α), l.getD 0 (i x) = (l ++ [i x]).getD 0 0 from fun l x => hg l (i x)]
  fun_prop

@[fun_prop] theorem remove_poly {i : α → ℕ} {w : α → Wiring}
    (hi : ComputableInPolyTime i enc encNat) (hw : ComputableInPolyTime w enc encEdgeList) :
    ComputableInPolyTime (fun x => removeAt (i x) (w x)) enc encEdgeList := by
  unfold removeAt
  simp only [bne_eq]
  fun_prop

def splice (W : Wiring) (e : Wire) := (contract W e).getD []
def compress (W D : Wiring) := D.foldl splice W

theorem splice_poly :
    ComputableInPolyTime (fun p : Wiring × Wire => splice p.1 p.2)
      (encProd encEdgeList Hub.encPair) encEdgeList := by
  have e (W : Wiring) (x : Wire) : splice W x =
      if partner x.1 W = x.2 ∨ partner x.1 W = x.1 ∨ partner x.2 W = x.2 then []
      else (partner x.1 W,partner x.2 W) :: removeAt x.1 (removeAt x.2 W) := by
    simp [splice,contract]; grind
  simp only [e]
  fun_prop


theorem compress_eq {W D R : Wiring} (h : reduceWires W D = some R) : compress W D = R := by
  induction D generalizing W with
  | nil => exact Option.some.inj h
  | cons e D ih =>
    rw [reduceWires] at h
    unfold compress
    rw [List.foldl_cons,splice]
    cases he : contract W e with
    | none => simp [he] at h
    | some t =>
      simp only [he,Option.bind_some] at h
      exact ih h

theorem compress_spec {S : List ℕ} {W D : Wiring} (h : Layout S W D)
    (hn : ¬ Detached S (W ++ D)) :
    Projects S (W ++ D) (compress W D) ∧ (ends (compress W D)).Nodup := by
  obtain ⟨R,hr,hp,hd⟩ := h.success hn
  rw [compress_eq hr]
  exact ⟨hp,hd⟩

theorem splice_shrinks (W : Wiring) (e : Wire) :
    (splice W e).length ≤ W.length ∧ ends (splice W e) ⊆ ends W := by
  unfold splice contract
  simp only
  split
  · simp [ends]
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at h
    have hx : e.1 ∈ ends W := by_contra fun hn => h.1.2 (absent hn).2
    have hy : e.2 ∈ ends W := by_contra fun hn => h.2 (absent hn).2
    have hx' := (endpoints (partner_mem hx)).2
    have hy' := (endpoints (partner_mem hy)).2
    have hl : (removeAt e.2 W).length < W.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      rcases partner_mem hy with he|he
      · exact ⟨_,he,by simp⟩
      · exact ⟨_,he,by simp⟩
    simp only [Option.getD_some,List.length_cons]
    refine ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (List.length_filter_le _ _) hl),?_⟩
    intro u hu
    change u ∈ partner e.1 W :: partner e.2 W :: ends (removeAt e.1 (removeAt e.2 W)) at hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hx'
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hy'
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
    exact List.mem_flatMap.mpr ⟨v,(List.mem_filter.mp (List.mem_filter.mp hv).1).1,hu⟩

theorem wire_length (W : Wiring) (u : ℕ) (hu : u ∈ ends W) :
    (encNat u).length ≤ (encEdgeList W).length := by
  obtain ⟨⟨i,j⟩,he,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [encEdgeList,encList_append,encList_cons,List.length_append,length_delimit,length_encProd]
  rcases h with rfl|rfl <;> omega

@[fun_prop] theorem compress_poly {w d : α → Wiring}
    (hw : ComputableInPolyTime w enc encEdgeList) (hd : ComputableInPolyTime d enc encEdgeList) :
    ComputableInPolyTime (fun x => compress (w x) (d x)) enc encEdgeList := by
  let size := fun x => (encEdgeList (w x)).length
  have hs : PolyBounded (fun x => (enc x).length) size := hw.polyBounded_length
  refine foldl_inv (step := splice) hd hw splice_poly
    (fun x R => R.length ≤ (w x).length ∧ ends R ⊆ ends (w x))
    (fun _ => ⟨le_rfl,fun _ h => h⟩) ?_
    (hs.mul (((PolyBounded.const 2).mul
      ((((PolyBounded.const 2).mul hs).add (.const 1)).add hs)).add (.const 1))) ?_
  · intro x R e _ h
    obtain ⟨hl,hv⟩ := splice_shrinks R e
    exact ⟨hl.trans h.1,fun _ hu => h.2 (hv hu)⟩
  · intro x R h
    apply length_encList_le_mul Hub.encPair (h.1.trans (length_le_length_encList _ _))
    rintro ⟨i,j⟩ he
    have hi := wire_length (w x) i (h.2 (List.mem_flatMap.mpr ⟨_,he,by simp⟩))
    have hj := wire_length (w x) j (h.2 (List.mem_flatMap.mpr ⟨_,he,by simp⟩))
    simp only [Hub.encPair,length_encProd,size]
    omega

end SmithOdd.Pairing
