module

public import AtCenter

@[expose] public section

/-! The global row at a private visit, after the two framing commands.
All other blocks containing this bit still carry the idle matching. -/
namespace SmithOdd.Short.Geometry
open Network Undirected Pairing Pairing.Schedule Steps Visits Short.Tape
open SelectorBlock.Interval (shift)
variable (M : Networks) (z : Known)

def snap (i : ℕ) := stateAt (Slots.input M z) (Slots.commands M z) (index M z i)
def hit (i : ℕ) := Pairing.target (Slots.commands M z) (index M z i)

def leg (d : Bool) := if d then 3 else 4
theorem leg_eq (d : Bool) : link Fast.routes d = (leg d,5) := by cases d <;> decide +kernel

structure Snapshot (i : ℕ) (s : Schedule.Bank) (d : Bool) : Prop where
  view : View (Slots.span M z) (Slots.domain M z) (Slots.address M z) s (snap M z i)
    (redirect (Slots.address M z) (owner M z i))
  tie : partner (offset M z i) (snap M z i) = offset M z i + 26
  pivot : hit M z i = offset M z i + leg d
  main : s (owner M z i) = Slots.place M z (owner M z i) (side Fast.routes d)
  idle : ∀ j ∈ keys M z, j ≠ owner M z i →
    ∃ e, s j = Slots.place M z j (Slots.localState e) ∧ (used (Slots.resolve M z j) i → e = none)

theorem step_at (W Y : Wiring) (A B C : Schedule.Script) (k : ℕ)
    (hy : Y = (compile W A).foldl step W) (hk : k = A.length + 2)
    (a e f b u v : ℕ) (h : compile Y B = [(e,f),(b,a),(u,v),(e,a),(1,f)]) :
    stateAt W (compile W (A ++ B ++ C)) k = step (step Y (e,f)) (b,a) ∧
      Pairing.target (compile W (A ++ B ++ C)) k = u := by
  rw [List.append_assoc,compile_append,← hy,compile_append,h,hk,← Schedule.compile_length W A]
  rw [at_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,←hy,Pairing.target,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 800000 in
theorem snapshot {i : ℕ} (hi : i ∈ ids M z) : ∃ s d, Snapshot M z i s d := by
  have h0 := ((id_iff M z i).mp hi).1.ne'
  have ht := (index_iff M z ((id_iff M z i).mp hi).2).mp rfl
  obtain ⟨r,t,c,j,U,hp,hk,hc,hi',hu,hn,hr⟩ :=
    Slots.locate (Slots.initial_table M z) (Slots.reflects_initial M z) (Slots.build_ready M z _)
      (Slots.occupancy M z) (Slots.erase M z) (Slots.active_initial M z)
      (Visits.verified M z (v := fun _ => false) rfl) ht
  have hj : j = owner M z i := by
    have h := owned_job M z (j,fire c) (by rw [hp]; simp)
    change c.target ≠ 0 → j = owner M z c.target at h
    rw [hi'] at h
    exact h h0
  subst j
  obtain ⟨s,hs,hw⟩ := hr.finish
  let j := owner M z i
  let Y := Slots.stateAfter M z (Slots.input M z) r
  let a := offset M z i
  let e := a + 26
  have hd := owner_domain M z hi
  have hR := hw.region j hd
  have hS := hw.store j hd
  have hm := Moved.enter hR hw.cover hw.pivot hS
  have hv := (Slots.line M z (fun _ => false)).detour_view hw hd hR hm
  rw [Function.update_eq_self] at hv
  have hleg := (Slots.placed (a := fire c) hs).legal
  have hstep := (visit_local hS hw.cover hR.sparse hw.pivot rfl
    (hR.separate hw.cover hw.pivot hS) hleg).1
  have hc' : compile Y (Slots.expand M z [(j,fire c)]) =
      [(e,partner e Y),(partner 0 (s j),a),(a+leg c.rev,a+5),(e,a),(1,partner e Y)] := by
    change compile Y (visit a e (Slots.place M z j [link Fast.routes c.rev])) = _
    rw [show compile Y (visit a e (Slots.place M z j [link Fast.routes c.rev])) =
       [(e,partner e Y),(partner 0 (s j),a)] ++ Slots.place M z j [link Fast.routes c.rev] ++
       [(e,a),(1,partner e Y)] from hstep,leg_eq]
    cases c.rev <;> rfl
  have eq : Slots.framed M z =
      Slots.expand M z r ++ Slots.expand M z [(j,fire c)] ++ Slots.expand M z t := by
    rw [←Slots.expand_append,←Slots.expand_append,←Slots.expand_eq,hp,List.append_assoc]
    rfl
  have hy : snap M z i = entry Y a e ∧ hit M z i = a + leg c.rev := by
    unfold snap hit Slots.commands
    rw [eq]
    have hh := step_at (Slots.input M z) Y (Slots.expand M z r) _ (Slots.expand M z t) (index M z i)
      rfl (by rw [Slots.expand_length]; exact hk) _ _ _ _ _ _ hc'
    simp only [entry,show partner a Y = partner 0 (s j) from hS.start hR.sparse]
    exact hh
  refine ⟨s,c.rev,?_,?_,hy.2,hs.lookup,?_⟩
  · rw [hy.1]; exact hv
  · rw [hy.1]; exact hm.turn
  intro l hl hne
  obtain ⟨q,hq,rfl⟩ := Slots.exists_cell hn hl
  refine ⟨q.2,hs q hq,?_⟩
  rw [Slots.resolve_eq q.1 (Slots.occupied hn q hq)]
  intro huse
  rcases Multiset.mem_add.mp hq with hq|hq
  · obtain rfl := Multiset.mem_singleton.mp hq
    exact (hne rfl).elim
  cases hd' : q.2 with
  | none => rfl
  | some b =>
    have hb : (q.1.2,b) ∈ Slots.active U :=
      (Multiset.mem_filterMap _ _).mpr ⟨q,hq,by simp [hd']⟩
    rw [hu,Multiset.mem_coe] at hb
    have hsafe := verified_safe M z c hc (hi' ▸ h0)
    exact (hsafe.2.2.2.2 _ hb (by rw [hi']; exact huse)).elim

theorem cross_program {i : ℕ} (hi : i ∈ ids M z) {f : Color ℕ} {q : Bool}
    (h : Respects (snap M z i) (_root_.SmithOdd.Tape.crossed 0 (hit M z i) f q)) :
    ∃ g, program M z f g ∧ Punctured (L M z) (mark M z i) g ∧ g (mark M z i) = q := by
  obtain ⟨hw,hl,_⟩ := Slots.root_trace M z (v := fun _ => false) rfl
  have hk := index_lt M z ((id_iff M z i).mp hi).2
  obtain ⟨g,hg,hc⟩ := (_root_.SmithOdd.Tape.realize_cross (trace_spec hw hl).2 hk).1.mp h
  exact ⟨g,hg,⟨_,hk,rfl,hc.2⟩,hc.1⟩
end SmithOdd.Short.Geometry
