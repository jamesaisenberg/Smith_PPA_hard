import ShortRootCost

/-!
Entry point for the shorter proof. The source and visit theorems are
unconditional. ShortComplete.lean supplies the realization of ShortAdapter.lean
and proves graph hardness. MainTheorem.lean gives the size and degree bounds.
-/
namespace SmithOdd.Short
open Cslib.Complexity Undirected Turing.MultiTapeTM Pairing Pairing.Schedule Pairing.Net
open SmithOdd.Short.Tape

theorem another_total (M : Networks) : IsTotalSearch (Another M) := by
  intro z
  obtain ⟨s,hs⟩ := find_total z
  exact ⟨_,(another_iff M z (publicTape M z s)).mpr (by rw [public_inverse M z _ hs.1]; exact ⟨hs,rfl⟩)⟩

/-- Source hardness and the tape-to-selector calculation. No graph hypothesis. -/
structure Checked (M : Networks) : Prop where
  fromLeaf : SearchReducible encLeaf encKnown Leaf (Another M)
  hard : SearchHard @PPA encKnown (Another M)
  total : IsTotalSearch (Another M)
  canonical : ∀ z w, Another M z w ↔
    Find z (w.take (leftSize z.val)) ∧ publicTape M z (w.take (leftSize z.val)) = w
  known : ∀ z, Accepted M z (publicTape M z (knownKey z))
  supplyCost : ComputableInPolyTime (fun z => publicTape M z (knownKey z)) encKnown encBits
  forwardCost : ComputableInPolyTime (F M) encKnown encGates
  backwardCost : ComputableInPolyTime (G M) encKnown encGates
  centers : ∀ z, Steps.safe (Steps.run M z) ∧ (Steps.targets (Steps.run M z)).Nodup ∧
    (∀ i, i ∈ Steps.targets (Steps.run M z) ↔ i ≤ Tape.size M z) ∧
    (∀ c ∈ Steps.run M z, c.target = 0 ↔ c = Steps.cv M z)
  walk : ∀ z v, v 0 = false → Steps.Walk v (Steps.run M z) False False
  visits : ∀ z v, v 0 = false → Visits.Runs v (Visits.start (Steps.cx M z))
    (Visits.script M z) (Visits.start (Steps.cc M z)) (Steps.run M z)
  blocksCost : ComputableInPolyTime (Visits.blocks M) encKnown Visits.encSelectors
  visitCost : ComputableInPolyTime (fun z => (Visits.script M z).map Visits.code)
    encKnown Visits.encVisits
  lossless : ∀ z, ((Visits.script M z).map Visits.code).map Visits.unpack = Visits.script M z
  execution : ∀ z, Slots.Exec (Slots.initial M z) (Slots.program M z) (Slots.final M z)
  actions : ∀ z, (Slots.program M z).map Prod.snd = Visits.script M z
  allocation : ∀ z k, ∃ K, Slots.Exec (Slots.initial M z) ((Slots.program M z).take k) K ∧
      Slots.Exec K ((Slots.program M z).drop k) (Slots.final M z) ∧
      Slots.nodes K = ↑(Slots.table M z) ∧ (Slots.labels K).Nodup
  addressed : ∀ z j, j ∈ Slots.program M z →
      (Slots.table M z)[Slots.addr M z j.1]? = some (j.1,Slots.selector j.2) ∧
      Slots.addr M z j.1 < 2 * Tape.size M z - 1 ∧
      (Visits.blocks M z)[Slots.addr M z j.1]? = some (Slots.selector j.2)
  occupied : ∀ z, Slots.active (Slots.initial M z) = Visits.start (Steps.cx M z) ∧
      Slots.active (Slots.final M z) = Visits.start (Steps.cc M z)
  expanded : ∀ z W, (compile W (Slots.framed M z)).length =
      39 * Tape.size M z + 95 * width z.val + 47
  spanCost : ComputableInPolyTime (Slots.span M) encKnown encNat
  inputCost : ComputableInPolyTime (Slots.input M) encKnown encEdgeList
  commandsCost : ComputableInPolyTime (Slots.commands M) encKnown encEdgeList
  globalTrace : ∀ z v, v 0 = false →
      Matches (Slots.span M z) (Slots.input M z) ∧
      legalWord (Slots.input M z) (Slots.commands M z) = true ∧
      Matches (Slots.span M z) (Slots.data M z v) ∧
      (Slots.commands M z).length = Visits.length (Visits.script M z) ∧
      Visits.Trace v (Visits.start (Steps.cx M z)) (Visits.script M z)
        (Visits.start (Steps.cc M z)) (Steps.run M z)
        (fun k => Passes (Slots.span M z)
          (stateAt (Slots.input M z) (Slots.commands M z) k) (Slots.data M z v))
  traceEq : Visits.OtherTrace M = Another M
  traceHard : SearchHard @PPA encKnown (Visits.OtherTrace M)
  commandSlots : ∀ z i, (∃! k, Visits.target (Visits.script M z) k = some i) ↔ i ≤ Tape.size M z
  publicCommand : ∀ z k, Visits.target (Visits.script M z) k = some 0 ↔ k = 61
  selectors : ∀ z, (Visits.blocks M z).length = 2 * Tape.size M z - 1
  commands : ∀ z, Visits.length (Visits.script M z) =
    39 * Tape.size M z + 95 * width z.val + 47
  publicIndex : ∀ z, ∃ U V, Visits.script M z = U ++ Visits.fire (Steps.cv M z) :: V ∧
    Visits.length U + 2 = 61

theorem checked (M : Networks) : Checked M where
  fromLeaf := leaf_reduces_find.trans (reduction M)
  hard := hard M
  total := another_total M
  canonical := another_iff M
  known := supplied M
  supplyCost := supplied_poly M
  forwardCost := F_poly M
  backwardCost := G_poly M
  centers := Steps.private_verified M
  walk z _ hv := (Steps.verified M z hv).1
  visits z _ hv := Visits.verified M z hv
  blocksCost := Visits.blocks_poly M
  visitCost := Visits.script_poly M
  lossless z := Visits.decode_list _
  execution := Slots.occupancy M
  actions := Slots.erase M
  allocation := Slots.all_slots M
  addressed := Slots.addressed M
  occupied z := ⟨Slots.active_initial M z,Slots.active_final M z⟩
  expanded := Slots.framed_length M
  spanCost := Slots.span_poly M
  inputCost := Slots.input_poly M
  commandsCost := Slots.commands_poly M
  globalTrace z _ hv := Slots.root_trace M z hv
  traceEq := Visits.search_eq M
  traceHard := by rw [Visits.search_eq]; exact hard M
  commandSlots := Visits.command_slots M
  publicCommand := Visits.public_target M
  selectors := Visits.length_blocks M
  commands := Visits.length_script M
  publicIndex := Visits.public_offset M

theorem short_program : ∃ M : Networks, Checked M := by
  obtain ⟨M⟩ := uniform
  exact ⟨M,checked M⟩

/-- Exactly the remaining inputs to the conditional proof of the SMITH reduction. -/
theorem with_layout {M : Networks} (P : Layout M) (hp : P.Poly) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  P.reduction hp

end SmithOdd.Short

#print axioms SmithOdd.Short.short_program
#print axioms SmithOdd.Short.with_layout
