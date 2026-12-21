module
public import SmithOdd.ReturnRoot

/-! Verify the projection criterion from a concrete last-interval
allocation and the entry state of the marked visit. -/
@[expose] public section
namespace SmithOdd.Undirected.ReturnPath
open Network Pairing Pairing.Schedule Tape Hub Hub.ReadPlan Hub.ReadChain Hub.ReadChain.Diagram

open MixedGrid (width domain address routes)
open Grid (occ Rows)
variable {N : ℕ} {r : Rows} {W : Pairing.Wiring} {d : Bank} {F : Block.ArraySpec}
    {L Q R : List Schedule.Event} {q : Schedule.Event} {I : MixedGrid.Inputs}
    {M : Memory} (P : ReadPlan M)

theorem entered (p : Plan (width N) W (domain N) (routes N F) (address N) Q)
    (he : Q = L ++ q :: R) (hm : M.root = p.root) (hl : Line (width N) (domain N) (address N) d)
    (hy : P.y = marker (address N) (beforeJobs (routes N F) L q)) :
    Entered (width N) (domain N) (address N) (middle (routes N F) q (rev q)) (M.root.inner P.k)
      (main q) (distinguished (routes N F) q).1 := by
  subst Q
  obtain ⟨j,hj,he,_,_⟩ := p.boundary
  have hk : P.k = j := by unfold ReadPlan.k; omega
  have hrow : p.root.row (j+1) = p.root.inner j := by
    unfold Word.row displayed Tape.atRow Word.inner
    rw [ite_eq_right (by omega : j+1 ≠ 0),
      ite_eq_left (by omega : j+1 ≤ p.root.cmds.length+1),Nat.add_sub_cancel]
  have hb : (batch (address N) (beforeJobs (routes N F) L q)).length+2 = j+1 := by
    unfold Schedule.marker at he; omega
  rw [hm,hk,← hrow,← hb]
  exact p.interior hl

theorem all_inputs (h : MixedGrid.Assigned N r I M) (hy : I.y = P.y)
    (hp : P.offset = Grid.left N) (i : ℕ) (hi : i ≠ P.y) (u : ℕ) (hu : u ∈ M.occ i) :
    ReadPlan.Input P.offset (projection N r P.y) I.a I.t I.x i u := by
  rw [h.occ,MixedGrid.occ_eq,List.mem_append] at hu
  rcases hu with hu|hu
  · exact .inr (.inr (.inr fun _ hj => constant_slot hu hi hj))
  rw [MixedGrid.more_mem] at hu
  unfold ReadPlan.Input
  grind

theorem verified (p : Plan (width N) W (domain N) (routes N F) (address N) Q)
    (he : Q = L ++ q :: R) (hm : M.root = p.root) (hl : Line (width N) (domain N) (address N) d)
    (hy : P.y = marker (address N) (beforeJobs (routes N F) L q))
    (hn : main q = N) (h : MixedGrid.Assigned N r I M) (hI : I.y = P.y)
    (hp : P.offset = Grid.left N) (hd : P.dirs = List.replicate (occ N r P.y).length true)
    (hr : P.Route (projection N r P.y)) (hg : Clear N r P.y q) :
    P.Marked (routes N F) (address N) Q := by
  refine ⟨L,q,R,he,hy,?_,_,I.a,I.t,I.x,hr,?_,fun i _ => all_inputs P h hI hp i,?_⟩
  · rw [hn,hp,MixedGrid.last]
  · obtain ⟨ha,ht,hx,_⟩ := h.extra
    rw [h.fixed,hd]
    exact projects_fixed P.ne (M.scheme.child_ne ha) (M.scheme.child_ne ht)
      (M.scheme.child_ne hx) hI
  have hv := entered P p he hm hl hy
  rw [hn] at hv
  rw [ReadPlan.rest,hp,hd]
  exact project_root hv hn hg

theorem clear_of_guard {m t : Keys} (h : Grid.Targets m t) {y : ℕ}
    (hy : y ∈ Grid.hiddenIds t) (hs : ∀ j ∈ guards q, Grid.Avoids (F j) y) :
    Clear N (Grid.assign (Block.rows F) (Grid.key m t)) (Grid.key m t y) q := by
  intro j hj u hu
  obtain ⟨i,hi,ht⟩ := h.touch hy hu
  have hn : i ≠ j := by rintro rfl; exact ht.not_avoids (hs i hj)
  have he := ht.inside
  simp only [Inside,Grid.left] at he ⊢
  omega

end SmithOdd.Undirected.ReturnPath
