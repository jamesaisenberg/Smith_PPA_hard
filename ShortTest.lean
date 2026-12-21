module

public import ShortPlaced

@[expose] public section

/-! Every individual command within a visit has the predicted test on
the actual, globally addressed matching. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Function
open SelectorBlock.Interval (shift inj)
variable {M : Networks} {z : Known} {v : Setting} {F : Judge} {s : Schedule.Bank}
    {H U : State} {i : ℕ} {b : Sel} {d : Option Bool} {W : Wiring}

def cellTest (v : Setting) (c : Cell) := seen v c.1.2 (localState c.2)

theorem contribution_iff (v : Setting) (b : Sel) (d : Option Bool) :
    ok v (contribution b d) ↔ seen v b (localState d) := by
  cases d with
  | none =>
    have ht : seen v b (localState none) := (Visits.sound v b).rest 0 trivial
    simp [ht,contribution,ok]
  | some d => rw [contribution,ok_one]; exact (side_eval ..).symm

theorem active_iff (v : Setting) (H : State) : ok v (active H) ↔ ∀ c ∈ H, cellTest v c := by
  induction H using Multiset.induction_on with
  | empty => simp [active,ok]
  | cons c H ih =>
    rw [←Multiset.singleton_add]
    change ok v (active (row c.1 c.2 + H)) ↔ _
    rw [active_add,ok_add,row_contribution,contribution_iff,ih]
    simp [cellTest]

theorem accepts_iff (ht : tests M z v F) (hn : nodes H = ↑(table M z)) (hs : reflects M z H s) :
    Accepts (domain M z) F s ↔ ok v (active H) := by
  rw [active_iff]
  have he (c : Cell) (hc : c ∈ H) : F c.1.1 (s c.1.1) ↔ cellTest v c := by
    rw [hs c hc]
    exact ht _ (occupied hn c hc) _ (local_matches c.2)
  constructor
  · intro h c hc
    exact (he c hc).mp (h _ (List.mem_map_of_mem (f := Prod.fst) (occupied hn c hc)))
  · intro h i hi
    obtain ⟨c,hc,rfl⟩ := exists_cell hn hi
    exact (he c hc).mpr (h c hc)

theorem accepts_update (ht : tests M z v F)
    (hn : nodes (row (i,b) d + U) = ↑(table M z)) (hs : reflects M z (row (i,b) d + U) s)
    (hw : Matches 26 W) :
    Accepts (domain M z) F (update s i (place M z i W)) ↔
      ok v (active U) ∧ seen v b W := by
  have hm : ((i,b),d) ∈ row (i,b) d + U :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))
  have hi : (i,b) ∈ table M z := occupied hn _ hm
  have hf : domain M z i := List.mem_map_of_mem (f := Prod.fst) hi
  have he (c : Cell) (hc : c ∈ U) :
      F c.1.1 (update s i (place M z i W) c.1.1) ↔ cellTest v c := by
    have hh : c ∈ row (i,b) d + U := Multiset.mem_add.mpr (.inr hc)
    rw [update_of_ne (absent hn c hc),hs c hh]
    exact ht _ (occupied hn c hh) _ (local_matches c.2)
  rw [active_iff]
  constructor
  · intro h
    refine ⟨fun c hc => (he c hc).mp
      (h _ (List.mem_map_of_mem (f := Prod.fst) (occupied hn c (Multiset.mem_add.mpr (.inr hc))))),?_⟩
    have hx := h i hf
    rw [update_self] at hx
    exact (ht _ hi W hw).mp hx
  · rintro ⟨h,hb⟩ j hj
    obtain ⟨c,hc,rfl⟩ := exists_cell hn hj
    rcases Multiset.mem_add.mp hc with hc|hc
    · obtain rfl := Multiset.mem_singleton.mp hc
      simp only [update_self]
      exact (ht _ hi W hw).mpr hb
    · exact (he c hc).mpr (h c hc)

def observed (v : Setting) (U : State) (a : Action) (k : ℕ) :=
  ok v (active U) ∧ seen v (selector a) (stateAt (localState (src a)) (localWord a) (k-2))

variable {n : ℕ} {R : Wiring → Prop} {a : Action}
theorem visit_test (hr : Realizes n (domain M z) (address M z) F R) (ht : tests M z v F)
    (hn : nodes (row (i,selector a) (src a) + U) = ↑(table M z))
    (hs : reflects M z (row (i,selector a) (src a) + U) s)
    (hw : Ready n (domain M z) (address M z) s W) (k : ℕ) :
    R (stateAt W (compile W (expand M z [(i,a)])) k) ↔ observed v U a k := by
  have hi : domain M z i :=
    List.mem_map_of_mem (f := Prod.fst) (occupied hn ((i,selector a),src a)
      (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))))
  have h := hr.visit (physical M z (i,a)) hw hi (placed hs).legal k
  simp only [physical,hs.lookup,place] at h
  rw [rename_state (inj _) rfl] at h
  rw [expand,batch,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact h.trans (accepts_update ht hn hs
    (run_matches (local_matches (src a)) (legal_take (word_ok a).1 (k-2))))

end SmithOdd.Short.Slots
