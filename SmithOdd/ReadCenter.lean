module
public import SmithOdd.ReadStatic

/-! The two possible orientations of the center have exactly the same
open pairs after the crossing. Use the schedule's actual partner map
so edge orientation and list order are irrelevant. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing Pairing.Schedule ReadChain.Diagram SelectorBlock.Interval
open SelectorBlock (routes)
variable {M : Memory} (P : ReadPlan M)

private theorem included (dirs : List Bool) : blank.pairs ⊆ (skeleton dirs).wires := by
  suffices h : blank.pairs ⊆ (skeleton dirs).pairs from fun _ he => List.mem_cons_of_mem _ (h he)
  induction dirs using List.reverseRecOn with
  | nil => exact List.Subset.refl _
  | append_singleton L d ih =>
    rw [skeleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact fun _ he => List.mem_append_left _ (ih he)

def focus (rev : Bool) := if rev then 3 else 4

theorem focus_at (p : ℕ) (rev : Bool) :
    (link (relocate p routes) rev).1 = p+focus rev := by
  cases rev
  · rfl
  change partner 0 (side (relocate p routes) false) = _
  rw [position,show (0 : ℕ) = shift p 0 from rfl,rename_partner (inj p)]
  have he : partner 0 (side routes false) = 3 := by decide +kernel
  rw [he]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem local_test : ∀ (rev : Bool) (i : Fin 38),
    let u := i.val
    let v := partner u (side routes rev)
    let s := swap (focus rev) id
    u ∈ ends (side routes rev) ∧ v < 38 ∧
      (u ∈ ends SelectorBlock.Ownership.reserved ∨
        s u = s v ∨ (s u,s v) ∈ blank.pairs ∨ (s v,s u) ∈ blank.pairs) := by
  decide +kernel

/-- Just the pairs outside the active interval. The pivot belongs
to the interval and is handled by the local check. -/
def rest := (M.root.inner P.k).filter (fun e =>
  decide (e.1 ≠ 0 ∧ ¬ Inside P.offset (P.offset+38) e.1))

variable {P} {r : ℕ → ℕ}

theorem Route.swap_at (h : P.Route r) (rev : Bool) (i : ℕ) (hi : i < 38) :
    swap (P.offset+focus rev) r (shift P.offset i) = swap (focus rev) id i := by
  have hp : 0 < focus rev ∧ focus rev < 38 := by unfold focus; split <;> decide
  by_cases hi' : i = 0
  · simp [swap,shift,hi',h.block _ hp.1 hp.2]
  simp [swap,shift,hi',h.block _ (by omega : 0 < i) hi]

private theorem not_reserved {W K : Pairing.Wiring} (hd : (ends W).Nodup) (hs : K ⊆ W)
    {e : Wire} (he : e ∈ Word.omitPairs K W) : e.1 ∉ ends K := by
  let p := fun a => decide (a ∈ K)
  have hp : (W.filter p ++ Word.omitPairs K W).Perm W := List.filter_append_perm p W
  have hn : (ends (W.filter p ++ Word.omitPairs K W)).Nodup :=
    (hp.flatMap_right _).nodup_iff.mpr hd
  rw [ends_append,List.nodup_append] at hn
  intro h
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
  exact hn.2.2 _ (List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨hs ha,decide_eq_true ha⟩,hm⟩)
    _ (List.mem_flatMap.mpr ⟨e,he,by simp⟩) rfl


theorem center_project {rev : Bool} (h : P.Route r)
    (ht : target M.root.cmds P.k = P.offset+focus rev)
    (hs : Stores (M.root.inner P.k) 0 (side (relocate P.offset routes) rev))
    (ho : projects r P.rest (skeleton P.dirs).wires) :
    projects (swap (target M.root.cmds P.k) r)
      (Word.omitPairs (Word.reservedAt P.offset) (M.root.inner P.k)) (skeleton P.dirs).wires := by
  rw [ht]
  have hd := (middle_matches M.root.initial M.root.legal P.k).nodup
  intro e he
  have hw : e ∈ M.root.inner P.k := (List.mem_filter.mp he).1
  have ha : partner e.1 (M.root.inner P.k) = e.2 :=
    partner_of_mem hd (.inl hw)
  have localMate (i : ℕ) (hi : i < 38) : partner (shift P.offset i) (M.root.inner P.k) =
      shift P.offset (partner i (side routes rev)) := by
    rw [position] at hs
    have hm : shift P.offset i ∈ ends (Tape.rename (shift P.offset) (side routes rev)) := by
      rw [Tape.rename_ends]
      exact List.mem_map_of_mem (local_test rev ⟨i,hi⟩).1
    have hh := hs _ hm
    have hz : localName 0 = id := by funext j; simp [localName]; exact Eq.symm
    rw [hz,id_eq,id_eq,rename_partner (inj _)] at hh
    exact hh
  by_cases hc : e.1 = 0 ∨ Inside P.offset (P.offset+38) e.1
  · obtain ⟨i,hi,hx⟩ : ∃ i < 38, e.1 = shift P.offset i := by
      rcases hc with hz|hi
      · exact ⟨0,by decide,hz⟩
      · unfold Inside at hi
        exact ⟨e.1-P.offset,by omega,by unfold shift; split <;> omega⟩
    have hy : e.2 = shift P.offset (partner i (side routes rev)) := by
      rw [← ha,hx,localMate i hi]
    obtain ⟨_,hb,hr⟩ := local_test rev ⟨i,hi⟩
    rw [hx,hy,h.swap_at rev i hi,h.swap_at rev _ hb]
    rcases hr with hh|hh
    · have hn := not_reserved hd (P.held.abstract_row P.k) he
      rw [hx,Word.reservedAt,Tape.rename_ends] at hn
      exact (hn (List.mem_map_of_mem hh)).elim
    · exact hh.imp_right (Or.imp (included P.dirs ·) (included P.dirs ·))
  · have hn : e.2 ≠ 0 ∧ e.2 ≠ P.offset+focus rev := by
      have hp : partner e.2 (M.root.inner P.k) = e.1 := partner_of_mem hd (.inr hw)
      have aux (j : ℕ) (hj : j < 38) : e.2 ≠ shift P.offset j := by
        intro h'
        rw [h',localMate _ hj] at hp
        have hb : partner j (side routes rev) < 38 := (local_test rev ⟨j,hj⟩).2.1
        apply hc
        rw [← hp]
        unfold shift Inside
        split <;> omega
      exact ⟨aux 0 (by decide),by cases rev; exact aux 4 (by decide); exact aux 3 (by decide)⟩
    have h1 : e.1 ≠ P.offset+focus rev := by unfold Inside at hc; unfold focus; split <;> omega
    simp only [swap,ite_eq_right (not_or.mp hc).1,ite_eq_right h1,ite_eq_right hn.1,ite_eq_right hn.2]
    exact ho e (List.mem_filter.mpr ⟨hw,decide_eq_true (not_or.mp hc)⟩)

end SmithOdd.Hub.ReadPlan
