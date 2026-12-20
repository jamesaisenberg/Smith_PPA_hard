module
public import SmithOdd.LeafProgram
public import SmithOdd.SealRaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Reading and initializing the public assignment. The order in the
child list is the logical order of coordinates, independent of root slot
numbers. The two copies of the name and the three zero tag bits agree with
the original-vertex convention in LeafNames. -/
@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SmithOdd.Hub

namespace Payload

/-- L color zero, two endpoints equal, subdivision tag zero. -/
def key (u : Name) : Name := false :: (u ++ (u ++ [false,false,false]))

/-- The outputs of the circuit list the stored trace coordinates in order.
The R color starts with one and all further positions default to zero. -/
def word (c : CircuitCode) (u : Name) : Name :=
  key u ++ (evalCircuitOutputs c (key u) ++ [true])

/-- Phase zero omits edge 0–1, so the omitted-edge flag is the complement
of the stored bit. Values at the root and undeclared rings are ignored. -/
def flags (ids : List ℕ) (w : Name) (i : ℕ) : Bool :=
  !(w.getD (ids.idxOf i) false)

def exitAt (p : ℕ) : Move := ⟨0,p⟩

theorem child_bits (B : Board) (p : ℕ) (b : ℕ → Bool) :
    ((exitAt p).report B b).2.tail = B.children.map b := by
  change (B.children.map fun i => if (exitAt p).atRing i = 0 then b i else false) = _
  exact List.map_congr_left fun i hi => by simp [exitAt, Move.atRing, B.child_ne hi]

theorem nth_flag {ids : List ℕ} (h : ids.Nodup) (w : Name) {i : ℕ}
    (hi : i < ids.length) :
    (!flags ids w ids[i]) = w.getD i false := by
  simp only [flags,h.idxOf_getElem i hi,Bool.not_not]

def read (width : ℕ) (bs : Name) : Name :=
  (bs.tail.take width).map (!·)

/-- The public assignment in logical coordinate order. This definition
checks every child, including every zero to the right of the R color. -/
def Stores (ids : List ℕ) (b : ℕ → Bool) (w : Name) : Prop :=
  ∀ i (hi : i < ids.length), (!b ids[i]) = w.getD i false

theorem stores_read {ids : List ℕ} {c : CircuitCode} {u : Name}
    (room : u.length < ids.length) {b : ℕ → Bool} (h : Stores ids b (word c u)) :
    read u.length (ids.map b) = u := by
  apply List.ext_getElem
  · simp only [read,List.length_map,List.length_take,List.length_tail]
    exact min_eq_left (by omega)
  intro i hi hu
  simp only [read,List.getElem_map,List.getElem_take,List.getElem_tail]
  rw [h (i+1)]
  simp only [word,key,List.getD_eq_getElem?_getD,List.cons_append,
    List.getElem?_cons_succ,List.append_assoc,List.getElem?_append_left hu,
    List.getElem?_eq_getElem hu,Option.getD_some]

theorem stores_iff (S : Shape) {p : ℕ} (hp : p ≠ 0) (b : ℕ → Bool) (w : Name) :
    Stores S.children b w ↔
      (exitAt p).Same S.board b (flags S.children w) := by
  constructor
  · intro h i hi ha
    rcases (S.board.mem_rings.mp hi) with rfl|hi
    · simp [exitAt,Move.atRing,hp] at ha
    change i ∈ S.children at hi
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
    have e := (h j hj).trans (nth_flag S.nodup w hj).symm
    simpa using congrArg Bool.not e
  · intro h i hi
    have hm : S.children[i] ∈ S.board.children := List.getElem_mem hi
    have ha : (exitAt p).atRing S.children[i] = 0 := by
      simp [exitAt,Move.atRing,S.board.child_ne hm]
    rw [h _ (S.board.child hm) ha]
    exact nth_flag S.nodup w hi

def extract (x : Known × Report) : Name :=
  true :: false :: read x.1.val.1 x.2.2.tail

theorem reads (z : Known) (S : Shape) (p : ℕ) (c : CircuitCode)
    (room : z.val.1 < S.children.length) (e : Event z.val) (he : TestChange e) :
    extract (z,(exitAt p).report S.board
      (flags S.children (word c e.l.name))) = pack e := by
  obtain ⟨hlen,_,heq⟩ := (testChange_iff e).mp he
  refine Eq.trans ?_ (congrArg pack heq).symm
  change true :: false :: read z.val.1 _ = true :: false :: e.l.name
  rw [child_bits,← hlen]
  exact congrArg (fun u => true :: false :: u)
    (stores_read (ids := S.children) (c := c) (hlen.symm ▸ room)
      (fun _ hi => nth_flag S.nodup _ hi))

theorem width_poly : ComputableInPolyTime (fun z : Known => z.val.1) encKnown encUnary := by
  have h : ComputableInPolyTime (fun z : Known => z.val) encKnown encLeaf :=
    (ComputableInPolyTime.id' (encIn := encKnown)).of_enc_eq (fun _ => rfl)
  exact (ComputableInPolyTime.fst _ _).comp h

theorem extract_poly :
    ComputableInPolyTime extract (encProd encKnown encReport) encBits := by
  have hb := (ComputableInPolyTime.snd _ (encList encBool)).comp
    (ComputableInPolyTime.snd encKnown encReport)
  have ht := (listTail encBool).comp ((listTail encBool).comp hb)
  have hn := width_poly.comp (ComputableInPolyTime.fst encKnown encReport)
  have hf := of_finite (fun b : Bool => !b) (encIn := encBool) (encOut := encBool)
  exact bitsCons (.const true) (bitsCons (.const false)
    (listToBits.comp (hf.map.comp (listTakeWithInput ht hn))))

theorem flags_poly {S : Known → Shape} {c : Known → CircuitCode}
    (hs : Shape.Poly encKnown S)
    (hc : ComputableInPolyTime c encKnown Cslib.Circuits.Boolean.encCode) :
    ComputableInPolyTime (fun x : Known × ℕ =>
      flags (S x.1).children (word (c x.1) (zeroVertex x.1.val.1)) x.2)
      (encProd encKnown encNat) encBool := by
  have hu := computableInPolyTime_zeroVertex_comp width_poly
  have hk := bitsCons (.const false) (bitsAppend hu (bitsAppend hu (.const [false,false,false])))
  have hw := bitsAppend hk (bitsAppend (computableInPolyTime_evalCircuitOutputs hc hk)
    (.const [true]))
  have hp := ComputableInPolyTime.fst encKnown encNat
  have hi := idxOfWithInput (hs.children.comp hp) (ComputableInPolyTime.snd encKnown encNat)
  exact (of_finite (fun b : Bool => !b) (encIn := encBool) (encOut := encBool)).comp
    (listGetDWithInput (bitsToList.comp (hw.comp hp)) hi false)

end Payload
end SmithOdd.Undirected
