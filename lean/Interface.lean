import PhaseIO
import ExpansionCost
import MarkedTapes
import CompactChain

/-! Compose the color and path interfaces. Equality of states here includes
the choice of the removed port. In particular the two ends at R are distinct. -/
namespace SmithOdd.Short.Geometry
open Hub Undirected Pairing Network Cslib.Complexity Turing.MultiTapeTM
open SmithOdd.Short.Tape

def position (v : Move) := if v.slot = 0 then 0 else v.slot + 1

variable (M : Networks) (z : Known)
def assignment (b : ℕ → Bool) (i : ℕ) :=
  if i = 0 then false else !b (mark M z i)

theorem bits_eq (b : ℕ → Bool) :
    Net.bits (assignment M z b) 0 (Tape.size M z) = (markers M z).map (fun i => !b i) := by
  rw [Net.bits,markers,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [assignment,((id_iff M z i).mp hi).1.ne']

theorem accepted_len {w : Name} (h : Accepted M z w) : w.length = Tape.size M z := by
  obtain ⟨v,_,rfl,_⟩ := h
  simp [Net.bits]

theorem pub_ne : publicEnd M z ≠ 1 := by
  intro h
  exact (frame M z).one_out (h ▸ (board M z).pos_mem (board M z).root (pub_lt M z))

def runPath (a : ℕ) (v : Move) (b : ℕ → Bool) :=
  PathOK M z (assignment M z b) (position v) (decide (a = 1)) (OddPath.omitEdge (position v))

theorem public_iff {a : ℕ} {v : Move} (hv : (frame M z).Hole a v)
    (hr : v.ring = 0) (b : ℕ → Bool) :
    runPath M z a v b ↔ a = publicEnd M z ∧ v = publicMove ∧
      Accepted M z ((markers M z).map (fun i => !b i)) := by
  unfold runPath
  rw [path_exact M z (v := assignment M z b) (by simp [assignment]),bits_eq,accepted_iff]
  constructor
  · rintro ⟨hj,hl,_,hw⟩
    have ha := of_decide_eq_false hl
    have hm : v = publicMove := by
      cases v with
      | mk r i =>
        simp only [position] at hj
        change r = 0 at hr
        have : i = 123 := by split at hj <;> omega
        subst r i
        rfl
    subst v
    have he := hv.label
    rw [Frame.atCore,ite_eq_right ha] at he
    exact ⟨he.symm,rfl,hw⟩
  · rintro ⟨rfl,rfl,hw⟩
    exact ⟨rfl,decide_eq_false (pub_ne M z),fun _ _ => rfl,hw⟩

def chain (i : ℕ) := CompactChain.build (extra M z (child M z i))

theorem chain_size {i : ℕ} (hi : i ∈ (board M z).children) :
    (chain M z i).ring.n = (board M z).size i ∧ (chain M z i).ring.l = 11 := by
  obtain ⟨_,hn,hl,_⟩ := CompactChain.layout (extra M z (child M z i))
  refine ⟨hn.trans ?_,hl⟩
  change n M z (child M z i) = extent M z i
  simp [extent,(board M z).child_ne hi]

/-- Lift a coloring, requiring only that uniformity upstairs implies
uniformity on the window. No connectedness of remote blocks is assumed. -/
def Lift (F : Frame) (W : Pairing.Wiring) (a : ℕ) (m : ℕ → ℕ → Prop)
    (C : ChordRing) (E : Window) (w : Pairing.Wiring) :=
  ∀ g h : Color ℕ, (∀ i < C.r, g (E.port i) = h i) → E.allows g → Respects w h →
    ∃ u t : Color ℕ, F.kept m u ∧ Respects W t ∧
      (∀ x ∈ F.ends, t x = u (F.redirect a x)) ∧
      (Within F.core.vertices u (u 0) → Within (Network.ends W) t (u 0) →
       (∀ i < E.width, g i = h 0) ∧ ∀ i < C.r+C.n, h i = h 0)

theorem Lift.joined {F : Frame} {W w : Pairing.Wiring} {a : ℕ} {m : ℕ → ℕ → Prop}
    {C : ChordRing} {E : Window} (hl : Lift F W a m C E w) (ht : F.Test W a m) :
    E.Joined C w := by
  intro g h he hg hh
  obtain ⟨u,t,hu,hv,hb,hr⟩ := hl g h he hg hh
  exact (ht u t hu hv hb).elim hr

def activeW (v : Move) (d : Code) :=
  let B := (board M z).read d
  (chain M z v.ring).ring.physical v.slot ((frame M z).chordBit d v.ring) (B.bit v.ring)

/-- Three properties of the generated connections before suppression. -/
structure Diagram where
  W : Pairing.Wiring
  D : Pairing.Wiring
  cover : Pairing.Layout (frame M z).ends W D
  passive : ∀ a v b, (frame M z).Hole a v → v.Valid (board M z) →
    v.ring = 0 → b 0 = true →
    ((frame M z).Test (W++D) a (state ((frame M z).write a v b)).missing ↔ runPath M z a v b)
  active : ∀ (A : (frame M z).PairedEnds) a v d, Frame.Matching A a d →
    (frame M z).Hole a v → v.ring ≠ 0 →
    ∃ e t x, Lift (frame M z) (W++D) a (state d).missing
      (chain M z v.ring).ring ((chain M z v.ring).exterior e t x) (activeW M z v d)

namespace Diagram
variable {M z} (P : Diagram M z)

theorem placed {w : Name} (hw : Accepted M z w) :
    (frame M z).Test (P.W++P.D) (publicEnd M z) (state (place M (z,w))).missing := by
  apply (P.passive _ _ (flags M z w) (pub_hole M z) (pub_valid M z) rfl (by simp [flags])).mpr
  apply (public_iff M z (pub_hole M z) rfl _).mpr
  refine ⟨rfl,rfl,?_⟩
  rw [← phases_write M z _ (a := publicEnd M z) (d := place M (z,w)) (v := publicMove) rfl rfl,
    phases_inverse M z (accepted_len M z hw) rfl]
  exact hw

def paired : (frame M z).PairedEnds :=
  ⟨P.W,P.D,P.cover,(P.placed (supplied M z)).clean⟩

theorem root {a : ℕ} {v : Move} {d : Code} (h : Frame.Matching P.paired a d)
    (hv : (frame M z).Hole a v) (ht : (frame M z).Test (P.W++P.D) a (state d).missing) :
    v.ring = 0 := by
  by_contra hr
  have hi := ((board M z).mem_rings.mp hv.free.1).resolve_left hr
  have he := (h.child hv hi).2
  have hz : v.slot ≠ 0 := fun e => hr (hv.free.2.2.1 e)
  simp only [Move.atRing,ite_true,ite_eq_right hz] at he
  obtain ⟨e,t,x,hl⟩ := P.active _ _ _ _ h hv hr
  obtain ⟨hn,hl'⟩ := chain_size M z hi
  apply (chain M z v.ring).cuts e t x _ _ _ _ (hl.joined ht)
  rw [hn,hl']
  exact he

theorem classify (d : Code) : (state d).Valid P.paired.wiring.layout ↔
    ∃ w, Accepted M z w ∧ state d = state (place M (z,w)) := by
  constructor
  · rw [P.paired.valid]
    rintro ⟨a,ha,hp,hm,ht⟩
    change Frame.Matching P.paired a d at hm
    obtain ⟨v,hv⟩ := hm.hole ha
    have hr := P.root hm hv ht
    obtain ⟨hd,b,hb,he⟩ := hm.root_code hv hr hp
    rw [he] at ht
    have hs := (P.passive _ _ _ hv hd hr hb).mp ht
    obtain ⟨rfl,rfl,hw⟩ := (public_iff M z hv hr b).mp hs
    exact ⟨phases M (z,d),by rw [phases_write M z b hr he]; exact hw,normalize_flags M z b he⟩
  · rintro ⟨w,hw,he⟩
    rw [he,P.paired.valid]
    exact ⟨_,(pub_hole M z).port,rfl,place_matching M z P.paired w,P.placed hw⟩

end Diagram

variable {M} (P : ∀ z, Diagram M z)

def layout : Short.Layout M where
  wires z := (P z).paired.wiring
  place := place M
  phases := phases M
  classify z := (P z).classify
  inverse z _ _ hw := phases_inverse M z (accepted_len M z hw)

theorem cost (hw : ComputableInPolyTime (fun z => (P z).W) encKnown encEdgeList)
    (hd : ComputableInPolyTime (fun z => (P z).D) encKnown encEdgeList) :
    (layout P).Poly :=
  ⟨Frame.efficient (shape_cost M).sized (fun z => (P z).paired) hw hd,place_cost M,phases_cost M⟩

theorem reduction (hw : ComputableInPolyTime (fun z => (P z).W) encKnown encEdgeList)
    (hd : ComputableInPolyTime (fun z => (P z).D) encKnown encEdgeList) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  (layout P).reduction (cost P hw hd)

def leafTapes (M : Networks) (z : Known) :
    {u // goodLeaf z.val u} ≃ {w // PathTape M z w} where
  toFun u := ⟨_,(path_tape_iff M z _).mpr ((Transport.good_iff M z _).mpr ⟨u,u.property,rfl⟩)⟩
  invFun w := ⟨_,((Transport.canonical M z _).mp w.property).1⟩
  left_inv u := Subtype.ext (Transport.recover M z u.property)
  right_inv w := Subtype.ext ((Transport.canonical M z _).mp w.property).2

noncomputable def leafTours (z : Known) : {u // goodLeaf z.val u} ≃ (layout P).markedEdges z :=
  (leafTapes M z).trans ((layout P).bijection z)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.Diagram.classify
#print axioms SmithOdd.Short.Geometry.reduction
#print axioms SmithOdd.Short.Geometry.leafTours
