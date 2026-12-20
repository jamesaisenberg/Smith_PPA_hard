module
public import SmithOdd.ReadCenter

/-! The selector event in the actual schedule supplies both its center
command and its local programmable pairs. Outside it, only the projection
of fixed wires, dormant reads and remaining root pairs is required. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing Pairing.Schedule ReadChain.Diagram
variable {M : Memory} (P : ReadPlan M) {n : ℕ} {W : Pairing.Wiring} {D : ℕ → Prop}
  {T : Table} {B : Address} {Q : List Event} {d : Bank}

def Marked (T : Table) (B : Address) (Q : List Event) :=
  ∃ L e R, Q = L ++ e :: R ∧ P.y = Schedule.marker B (beforeJobs T L e) ∧
    T (main e) = SelectorBlock.Interval.relocate P.offset SelectorBlock.routes ∧
    ∃ r A F X, P.Route r ∧ projects r M.fixed (skeleton P.dirs).wires ∧
      (∀ i ∈ M.children, i ≠ P.y → ∀ u ∈ M.occ i, Input P.offset r A F X i u) ∧
      projects r P.rest (skeleton P.dirs).wires

theorem at_event {L R : List Event} {e : Event} (p : Schedule.Plan n W D T B (L ++ e :: R))
    (hm : M.root = p.root) (hl : Line n D B d)
    (hy : P.y = Schedule.marker B (beforeJobs T L e)) :
    target M.root.cmds P.k = (distinguished T e).1 ∧
    Stores (M.root.inner P.k) 0 (side (T (main e)) (rev e)) := by
  obtain ⟨j,hj,he,ht,_⟩ := p.boundary
  have hk : P.k = j := by unfold k; omega
  rw [hm,hk]
  refine ⟨ht,?_⟩
  have hv := p.interior hl
  have hs := hv.view.store _ hv.active
  have h1 := hl.span _ hv.active
  have hx : redirect B (main e) (B (main e)).1 = 0 := by
    simp [redirect,detour,show (B (main e)).1 ≠ (B (main e)).2 by omega]
  have hrow : p.root.row (j+1) = p.root.inner j := by
    unfold Word.row displayed Tape.atRow Word.inner
    rw [ite_eq_right (by omega : j+1 ≠ 0),
      ite_eq_left (by omega : j+1 ≤ p.root.cmds.length+1),Nat.add_sub_cancel]
  have hb : (batch B (beforeJobs T L e)).length+2 = j+1 := by unfold Schedule.marker at he; omega
  simpa only [viewName,hx,middle,Function.update_self,hb,hrow] using hs

theorem marked_shows (p : Schedule.Plan n W D T B Q) (hm : M.root = p.root) (hl : Line n D B d)
    (h : P.Marked T B Q) : P.Shows := by
  obtain ⟨L,e,R,rfl,hy,ht,r,A,F,X,hr,hf,ho,hx⟩ := h
  obtain ⟨ha,hs⟩ := P.at_event p hm hl hy
  rw [distinguished,ht,focus_at] at ha
  rw [ht] at hs
  have hw : P.Static r A F X := ⟨hr,hf,ho,center_project hr ha hs hx⟩
  exact P.shows hw.routed

end SmithOdd.Hub.ReadPlan
