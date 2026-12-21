module

public import SmithOdd.LeafMemory
public import SmithOdd.MixedRead

@[expose] public section

/-! All ordinary read placements, including occurrences inside the
selector. The exceptional child is handled by the chord argument. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)
variable {P R : List Schedule.Event} {q : Schedule.Event} {i : ℕ}

theorem assigned : MixedGrid.Assigned (N M z) (physicalRows M z) (physicalInputs M z) (memory M z) :=
  ⟨rfl,rfl,physical_listed M z,input_listed M z⟩

private theorem relabel (n : ℕ) (r : Grid.Rows) (k : ℕ → ℕ) (a t u w : ℕ) (b : Setting) :
    MixedGrid.rowsAt n r ⟨a,t,u,w⟩ (fun _ i => Grid.value b (k i)) =
    MixedGrid.rowsAt n (Grid.assign r k) ⟨k a,k t,k u,k w⟩ (fun _ => Grid.value b) := rfl

theorem supply (b : Setting) :
    Supplies (MixedGrid.width (N M z)) (MixedGrid.domain (N M z))
      (data M z (logical M z b)) ((memory M z).external b) := by
  rw [data,← MixedGrid.rowsAt_eq]
  unfold signals logical Grid.logical
  rw [relabel]
  exact (assigned M z).supplies b

private theorem except_second {a d c : Schedule.Event} {L : List Schedule.Event}
    (he : a :: d :: L = P ++ q :: R) (hn : P.length ≠ 1) :
    ∃ U V, a :: c :: L = U ++ q :: V ∧ P.length = U.length := by
  rcases P with _|⟨_,_|⟨_,P⟩⟩
  · have h := (List.cons.inj he).1
    exact ⟨[],c :: L,by rw [← h]; rfl,rfl⟩
  · exact (hn rfl).elim
  have h := (List.cons.inj (List.cons.inj he).2).2
  exact ⟨a :: c :: P,R,by rw [h]; rfl,rfl⟩

theorem unmodified (he : run M z = P ++ q :: R) (hn : P.length ≠ 1) :
    ∃ U V, events (program M z) = U ++ q :: V ∧ P.length = U.length := by
  rw [run_eq] at he
  rw [original_events]
  exact except_second he hn

theorem safe_at (he : run M z = P ++ q :: R) (hn : P.length ≠ 1)
    (ht : (targets (program M z)).getD P.length 0 ≠ 0) :
    Coherent (Grid.domain (N M z)) (Block.table (array M z)) q ∧
    Grid.Safe (array M z) q ((targets (program M z)).getD P.length 0) := by
  obtain ⟨U,V,hh,hl⟩ := unmodified M z he hn
  obtain ⟨B,t,L,hp,hb,rfl⟩ := Script.reflect hh
  rw [hl,hb,bit_at hp] at ht ⊢
  obtain ⟨hw,hg⟩ := (program_legal M z t (by rw [hp]; simp)).2.2 ht
  exact ⟨MixedGrid.regular_at hp,fun _ hi => hg _ (guard_slot hp hi),by
    unfold array; rw [main_slot hp]; exact hw⟩

theorem placed (b : Setting) (hi : i ∈ (memory M z).children) (hn : i ≠ Y M z) :
    ∃ P q R, run M z = P ++ q :: R ∧
      i = marker (addr M z) (beforeJobs (table M z) P q) ∧
      Placed (memory M z) i b (MixedGrid.width (N M z)) (MixedGrid.domain (N M z))
        (addr M z) (Schedule.middle (table M z) q (rev q)) (main q) (distinguished (table M z) q).1 := by
  have hh := (allocation M z).child ((perm_children M z).mem_iff.mp hi)
  obtain ⟨P,q,R,he,hk⟩ := marks_mem.mp hh
  have ht := (Grid.is_child (allocation M z) he).mp (hk ▸ (perm_children M z).mem_iff.mp hi)
  have hd : P.length ≠ 1 := by
    intro hc
    apply hn
    rw [hk,← Grid.mark_at _ _ he,hc]
    have hy : run M z = [opening M z] ++ selector M z :: suffix M z := run_eq M z
    rw [Y_at,← Grid.mark_at _ _ hy]; rfl
  obtain ⟨hq,hs⟩ := safe_at M z he hd ht
  have hw : wire M z ((targets (program M z)).getD P.length 0) = i :=
    (wire_at M z he ht).trans hk.symm
  have hu : (targets (program M z)).getD P.length 0 ∈ vars (program M z) := by
    have hl : P.length < (targets (program M z)).length := by
      rw [targets,List.length_map,← run_length,he]; simp
    exact Grid.hidden_mem.mpr ⟨by simp [List.getD_eq_getElem?_getD,hl],ht⟩
  have hm : (memory M z).mode i = Grid.direction (main q) := by
    rw [hk]
    exact Grid.mode_at _ _ he
  refine ⟨P,q,R,he,hk,⟨?_⟩⟩
  intro L s U ho
  have hx : s ∈ (memory M z).occ i := by rw [ho]; simp
  rw [(assigned M z).occ,MixedGrid.occ_eq,List.mem_append] at hx
  rcases hx with hx|hx
  · rw [← hw] at hx
    obtain ⟨j,hj,htouch⟩ := (allocation M z).touch (A := array M z) hu hx
    have hj' : Inside (addr M z j).1 (addr M z j).2 s := by
      rw [addr,MixedGrid.address,ite_eq_right hj.ne]
      exact htouch.inside.1
    refine ⟨j,_,_,?_,(assigned M z).wire hi ho hj.le hj' b⟩
    rw [hm]
    exact MixedGrid.ordinary_read htouch hs hj hq.atMain _ _ _
  have hj' : Inside (addr M z (N M z)).1 (addr M z (N M z)).2 s := by
    rw [addr,MixedGrid.address,ite_eq_left rfl]
    change Grid.left (N M z) < s ∧ s < Grid.left (N M z) + 38
    rw [MixedGrid.more_mem] at hx
    omega
  refine ⟨N M z,_,_,?_,(assigned M z).wire hi ho le_rfl hj' b⟩
  rw [hm]
  exact MixedGrid.selector_read hx hq _ _

theorem regular (b : Setting) : Regular (Y M z) (layoutPlan M z) (memory M z)
    b (data M z (logical M z b)) :=
  ⟨rfl,MixedGrid.line _ _ _ _,MixedGrid.sound _ _ _ _,run_correct M z (Grid.logical_zero _ _ _),
    supply M z b,(ends_false M z _).1,(ends_false M z _).2,fun _ => placed M z b⟩

end SmithOdd.Undirected.Book
