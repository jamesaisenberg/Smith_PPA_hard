import RootMoves
import GraphEncoding

/-! The encoder uses position 124 on the path. It writes an omitted 01
edge for a zero bit. The decoder reads exactly these edges from the
input graph's own child rows, in logical tape order. -/
namespace SmithOdd.Short.Geometry
open Hub Undirected Pairing Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open SmithOdd.Short.Tape

def publicMove : Move := ⟨0,123⟩
variable (M : Networks) (z : Known)
abbrev board := (frame M z).B
def publicEnd := (board M z).pos 0 123

theorem pub_lt : 123 < (board M z).size 0 :=
  lt_of_lt_of_le (by decide : 123 < 125) (long M z)

theorem pub_valid : publicMove.Valid (board M z) :=
  ⟨⟨(board M z).root,pub_lt M z,by simp [publicMove],fun _ => public_free M z⟩,.inr rfl⟩

theorem pub_hole : (frame M z).Hole (publicEnd M z) publicMove := by
  have hm := (pub_valid M z).1.mem
  change publicEnd M z ∈ (board M z).free at hm
  exact ⟨((frame M z).mem_ends _).mpr (.inr (.inr ⟨hm,
    (frame M z).root_clear (pub_lt M z)⟩)),(pub_valid M z).1,
    ((frame M z).normal ((board M z).free_core hm)).symm⟩

def flags (w : Name) (i : ℕ) : Bool :=
  if i = 0 then true else !(w.getD ((markers M z).idxOf i) false)
def place (q : Known × Name) :=
  (frame M q.1).write (publicEnd M q.1) publicMove (flags M q.1 q.2)
def phases (q : Known × Code) : Name :=
  ((board M q.1).decode q.2).2.tail.map (!·)

theorem place_matching (A : (frame M z).PairedEnds) (w : Name) :
    Frame.Matching A (publicEnd M z) (place M (z,w)) :=
  Frame.of_write A (pub_hole M z) (pub_valid M z) _ (Frame.root_seam (pub_valid M z) rfl rfl)

theorem Frame.read_write {F : Frame} {v : Move} {a : ℕ} {b : ℕ → Bool} {d : Code}
    (hr : v.ring = 0) (he : state d = state (F.write a v b)) :
    (F.B.decode d).2.tail.map (!·) = F.B.children.map (fun i => !b i) := by
  change (F.B.children.map (fun i => (F.B.read d).bit i 0)).map _ = _
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hv : v.atRing i = 0 := by simp [Move.atRing,hr,F.B.child_ne hi]
  have hh := (F.B.records_write (v.label F.B) (v.marks b)).horiz i
    (F.B.child hi) 0 (F.B.zero_lt (F.B.child hi))
  change (state (F.write a v b)).missing _ _ ↔ _ at hh
  rw [← he,v.marks_zero,ite_eq_left hv] at hh
  apply congrArg Bool.not
  rw [Bool.eq_iff_iff,←hh]
  exact Graph.adjBool_eq_true_iff _ _ _

theorem phases_write {d : Code} (b : ℕ → Bool) {a : ℕ} {v : Move}
    (hr : v.ring = 0)
    (he : state d = state ((frame M z).write a v b)) :
    phases M (z,d) = (markers M z).map (fun i => !b i) :=
  Frame.read_write hr he

theorem phases_inverse {w : Name} (hw : w.length = Tape.size M z)
    {d : Code} (he : state d = state (place M (z,w))) :
    phases M (z,d) = w := by
  rw [phases_write M z (flags M z w) (v := publicMove) rfl he]
  have hl : (markers M z).length = w.length := by simp [markers,hw]
  apply List.ext_getElem (by rw [List.length_map,hl])
  intro i hi hj
  have hk : i < (markers M z).length := by omega
  have hm : (markers M z)[i] ∈ (board M z).children := List.getElem_mem hk
  have hn := (board M z).child_ne hm
  simp only [List.getElem_map,flags,ite_eq_right hn,(markers_nd M z).idxOf_getElem i hk,
    Bool.not_not,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]

theorem normalize_flags {d : Code} (b : ℕ → Bool)
    (he : state d = state ((frame M z).write (publicEnd M z) publicMove b)) :
    state d = state (place M (z,phases M (z,d))) := by
  have hd := (pub_valid M z).1
  have hh : publicMove.Same (board M z) b (flags M z (phases M (z,d))) := by
    intro i hi hz
    have hm : i ∈ markers M z := ((board M z).mem_rings.mp hi).resolve_left (by
      rintro rfl; contradiction)
    have hn : i ≠ 0 := (board M z).child_ne hm
    rw [phases_write M z b (v := publicMove) rfl he]
    simp [flags,hn,List.getD_eq_getElem?_getD,List.getElem?_idxOf hm]
  have eq := (Move.state_eq_iff hd hd _ _).mpr ⟨rfl,hh⟩
  exact he.trans (congrArg (State.mk (Frame.port (publicEnd M z))) (congrArg State.missing eq))

theorem flags_cost : ComputableInPolyTime
    (fun q : (Known × Name) × ℕ => flags M q.1.1 q.1.2 q.2)
    (encProd (encProd encKnown encBits) encNat) encBool := by
  have hx := ComputableInPolyTime.fst (encProd encKnown encBits) encNat
  have hi := ComputableInPolyTime.snd (encProd encKnown encBits) encNat
  have hj := idxOfWithInput ((markers_poly M).comp hx.fst') hi
  exact ite_decide (hi.decide_eq' (.const 0)) (.const true)
    ((of_finite Bool.not).comp (listGetDWithInput (bitsToList.comp hx.snd') hj false))

theorem public_cost : ComputableInPolyTime (publicEnd M) encKnown encNat :=
  (shape_cost M).sized.pos .id' (.const 0) (.const 123)

theorem place_cost : ComputableInPolyTime (place M) (encProd encKnown encBits) encCode := by
  have hw := Transport.write_cost (m := fun _ => publicMove)
    (b := fun q : Known × Name => flags M q.1 q.2)
    (Transport.sized_input (shape_cost M).sized) (.const (0,123)) (flags_cost M)
  exact (Frame.port_cost.comp ((public_cost M).comp (.fst _ _))).prod hw.snd'

theorem phases_cost :
    ComputableInPolyTime (phases M) (encProd encKnown encCode) encBits :=
  listToBits.comp ((ComputableInPolyTime.map (of_finite Bool.not)).comp
    ((listTail encBool).comp (shape_cost M).sized.decode.snd'))

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.phases_inverse
#print axioms SmithOdd.Short.Geometry.place_matching
#print axioms SmithOdd.Short.Geometry.place_cost
#print axioms SmithOdd.Short.Geometry.phases_cost
