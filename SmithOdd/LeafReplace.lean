module
public import SmithOdd.LeafReference

/-! Replacing the last physical ring. Cancel its old positive slots from
the endpoint count and put the new ones in their place. The delegated
pairs move from the root into the list of wires of the new ring. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

namespace Shape

def legs (S : Shape) (y : ℕ) := (positive (S.size y)).map (S.board.pos y)

private def segment (S : Shape) (j : ℕ) := (List.range (S.size j)).map fun i => (j,i)
private def keep (C : List ℕ) (d : ℕ × ℕ) :=
  decide (d.2 ≠ 0) && !(decide (d.1 = 0) && C.contains d.2)

private theorem last_free {S : Shape} {L : List ℕ} {y : ℕ}
    (h : S.children = L ++ [y]) :
    S.board.free = (0 :: (((0 :: L).flatMap S.segment).filter (keep S.children)).map
      S.board.point) ++ S.legs y := by
  have hy : y ∈ S.board.children := show y ∈ S.children by simp [h]
  have hn := S.board.child_ne hy
  have he : S.board.positions = (0 :: L).flatMap S.segment ++ S.segment y := by
    change (0 :: S.children).flatMap S.segment = _
    rw [h,← List.cons_append,List.flatMap_append,List.flatMap_singleton]
  have ht : ((S.segment y).filter (keep S.children)).map S.board.point = S.legs y := by
    unfold segment
    rw [List.filter_map,List.map_map]
    have hf : (List.range (S.size y)).filter (keep S.children ∘ fun i => (y,i)) =
        positive (S.size y) := by
      rw [pos_range (show 0 < S.size y from S.board.zero_lt (S.board.child hy))]
      rw [List.filter_cons]
      simp only [Function.comp_apply,keep,ne_eq,not_true_eq_false,decide_false,Bool.false_and,
        Bool.false_eq_true,ite_false]
      apply List.filter_eq_self.mpr
      intro i hi
      simp [keep,hn,(positive_mem.mp hi).1.ne']
    rw [hf]; rfl
  change (0 :: (S.board.positions.filter (keep S.children)).map S.board.point) = _
  rw [he,List.filter_append,List.map_append,ht,List.cons_append]

theorem free_balance {S T : Shape} {L : List ℕ} {y : ℕ}
    (hs : S.children = L ++ [y]) (ht : T.children = L ++ [y])
    (he : ∀ i ∈ 0 :: L, S.size i = T.size i) :
    (S.board.free ++ T.legs y).Perm (T.board.free ++ S.legs y) := by
  have ha : (0 :: L).flatMap S.segment = (0 :: L).flatMap T.segment := by
    apply List.flatMap_congr
    intro i hi; simp [segment,he i hi]
  have slots (A : Shape) (h : A.children = L ++ [y]) :
      A.slots = (0 :: L).flatMap A.segment ++ A.segment y := by
    change (0 :: A.children).flatMap A.segment = _
    rw [h,← List.cons_append,List.flatMap_append,List.flatMap_singleton]
  have hp : (((0 :: L).flatMap S.segment).filter (keep S.children)).map S.board.point =
      (((0 :: L).flatMap T.segment).filter (keep T.children)).map T.board.point := by
    rw [← ha,hs,ht]
    apply List.map_congr_left
    rintro ⟨i,j⟩ hij
    have hm := (List.mem_filter.mp hij).1
    change 2 * (S.slots.idxOf (i,j)+1) = 2 * (T.slots.idxOf (i,j)+1)
    rw [slots S hs,slots T ht,← ha,List.idxOf_append_of_mem hm,List.idxOf_append_of_mem hm]
  rw [last_free hs,last_free ht,hp,List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left _

end Shape

structure Replacement (D : Scheme) where
  y : ℕ
  earlier : List ℕ
  shape : Shape
  old : D.children = earlier ++ [y]
  new : shape.children = earlier ++ [y]
  sizes : ∀ i ∈ 0 :: earlier, D.shape.size i = shape.size i
  K : Pairing.Wiring
  U : Pairing.Wiring
  W : Pairing.Wiring
  delegate : (D.bare y).Perm (K ++ U)
  contacts : (ends W).Perm (ends K ++ D.terminalsAt y ++ shape.legs y)

namespace Replacement
variable {D : Scheme} (A : Replacement D)

theorem child : A.y ∈ D.children := by simp [A.old]

theorem old_contacts : (ends (D.piece A.y)).Perm
    (D.terminalsAt A.y ++ D.shape.legs A.y) := by
  have hl : D.loc A.y = D.shape.board.pos A.y := by
    funext k; simp [Scheme.loc,D.child_ne A.child]
  rw [Scheme.piece,hl]
  exact (D.word A.y).ends_perm _ _

theorem before : D.reference.wires.Perm (D.piece A.y ++ (A.K ++ A.U)) := by
  have hmem : A.y ∈ 0 :: D.children := List.mem_cons_of_mem _ A.child
  have h := (List.perm_cons_erase hmem).flatMap_right D.piece
  change (D.build.fixed ++ (0 :: D.children).flatMap D.piece).Perm _
  refine (h.append_left _).trans (List.Perm.trans ?_ (A.delegate.append_left _))
  simp only [List.flatMap_cons,Scheme.bare,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem cover : (ends (A.W ++ A.U)).Perm (ends D.build.bridges ++ A.shape.board.free) := by
  have hb : (ends D.reference.wires).Perm (ends (D.piece A.y ++ (A.K ++ A.U))) :=
    A.before.flatMap_right _
  rw [ends_append,ends_append] at hb
  have ho := Multiset.coe_eq_coe.mpr
    ((A.old_contacts.symm.append (List.Perm.refl _)).trans (hb.symm.trans D.reference.layout.cover))
  have ht := Multiset.coe_eq_coe.mpr A.contacts
  have hf := Multiset.coe_eq_coe.mpr (Shape.free_balance (S := D.shape) A.old A.new A.sizes)
  change (((D.terminalsAt A.y ++ D.shape.legs A.y) ++ (ends A.K ++ ends A.U) : List ℕ) :
    Multiset ℕ) = ((ends D.build.bridges ++ D.shape.board.free : List ℕ) : Multiset ℕ) at ho
  rw [ends_append,← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add] at ho ht hf ⊢
  rw [ht]
  refine add_right_cancel (b := (D.shape.legs A.y : Multiset ℕ)) ?_
  calc
    _ = (((D.terminalsAt A.y : Multiset ℕ) + (D.shape.legs A.y : Multiset ℕ)) +
        ((ends A.K : Multiset ℕ) + (ends A.U : Multiset ℕ))) + (A.shape.legs A.y : Multiset ℕ) := by
      ac_rfl
    _ = _ := by rw [ho,add_assoc,hf,add_assoc]

theorem fresh (x : ℕ) (hx : x ∈ ends D.build.bridges) : x ∉ A.shape.board.core.vertices := by
  intro hc
  have := D.bridge_odd _ hx
  have := A.shape.board.even_label hc
  omega

def raw : Raw where
  shape := A.shape
  wires := A.W ++ A.U
  bridges := D.build.bridges
  layout := ⟨A.cover.nodup_iff.mpr (List.nodup_append.mpr
    ⟨D.bridges_nd,A.shape.free_nd,by
      rintro x hx _ hf rfl; exact A.fresh _ hx (A.shape.board.free_core hf)⟩),A.cover⟩
  fresh := A.fresh

theorem frame : Raw.Frame D.reference A.raw A.y :=
  Raw.last_frame (L := A.earlier) A.old A.new A.sizes rfl

theorem split : A.raw.Split A.y (A.U ++ D.build.bridges) A.W := by
  refine ⟨show A.y ∈ A.shape.children by simp [A.new],?_,?_⟩
  · intro x hx
    exact A.frame.outside ((D.ref_split A.child A.delegate).external _ hx)
  · intro f
    change Respects ((A.W ++ A.U) ++ D.build.bridges) f ↔ _
    simp only [respects_append]; tauto

def Compatible := A.raw.Passive A.y A.W (D.interfaceAt A.y A.K)

theorem transfer (hp : A.Compatible) {d : Move} {b : ℕ → Bool} (hn : d.ring ≠ A.y) :
    A.raw.Accept d b ↔ D.build.Accept d b :=
  (A.frame.replace (D.ref_split A.child A.delegate) A.split (D.ref_passive A.child A.delegate)
    hp hn).symm.trans (D.build.accept_iff D.isolated.toRouted.toWellPlaced d b)

end Replacement
end SmithOdd.Hub
