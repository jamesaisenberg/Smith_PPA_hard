import ShortRootCost
import PathCost

/-! The path generator specialized to the compiled visits.
Use actual path labels 0,...,2L+2, with the boundary names following. -/
namespace SmithOdd.Short.Slots
open Network Pairing OddPath Undirected Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.SmithOdd.Tape (Names weave weave_ends)

variable (M : Networks) (z : Known)

def label (i : ℕ) := OddPath.T (commands M z).length + 1 + i
def emittedPath :=
  emitPath 0 (Pairing.target (commands M z)) (stateAt (input M z) (commands M z))
    (commands M z).length (label M z)

private theorem gen_poly {W P : Known → Pairing.Wiring}
    (hw : ComputableInPolyTime W encKnown encEdgeList)
    (hc : ComputableInPolyTime P encKnown encEdgeList) :
    ComputableInPolyTime (fun z => emitPath 0 (Pairing.target (P z)) (stateAt (W z) (P z))
      (P z).length (fun i => OddPath.T (P z).length + 1 + i)) encKnown encEdgeList := by
  have hm := (length_list Hub.encPair).comp hc
  have hb : Names encKnown (fun z i => OddPath.T (P z).length + 1 + i) := by
    have hx := ComputableInPolyTime.fst encKnown encNat
    have hi := ComputableInPolyTime.snd encKnown encNat
    exact (((_root_.SmithOdd.Tape.index_at (unary_to_binary.comp hm) 2).comp hx).binary_add'
      (.const 1)).binary_add' hi
  exact OddPath.emit_poly (M := fun a => stateAt (W a) (P a))
    (.const 0) (Pairing.target_poly hc) (by simpa [stateAt] using hw) hm hb

theorem emittedPath_poly : ComputableInPolyTime (emittedPath M) encKnown encEdgeList :=
  gen_poly (input_poly M) (commands_poly M)

private theorem gen_ports {W P : Pairing.Wiring} {N : ℕ} (hn : 0 < N)
    (hw : Matches N W) (hl : legalWord W P = true) (b : ℕ → ℕ) :
    let m := P.length
    (ends (emitPath 0 (Pairing.target P) (stateAt W P) P.length b)).Perm
      (0 :: OddPath.T m :: OddPath.T m :: ((List.range N).map b ++
        (List.range' 1 (2*m+1)))) := by
  obtain ⟨hs,hh⟩ := trace_spec hw hl
  have h := weave_ends (M := stateAt W P)
    (a := Pairing.target P) (m := P.length)
    (p := 0) (fun i => i-1) List.nodup_range
    (List.mem_range.mpr hn)
    (fun i hi => ⟨List.mem_range.mpr (Pairing.target_bound (hs _) (hh i hi)),(hh i hi).ne⟩)
    (hs 0) b
  have hr (i n : ℕ) : (List.range' (i+1) n).map (fun j => j-1) = List.range' i n := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [List.range'_succ,List.range'_succ,List.map_cons,Nat.add_sub_cancel]
      exact congrArg (i :: ·) (ih (i+1))
  rw [hr 1] at h
  exact List.Perm.cons _ (.cons _ (.cons _ h))

/-- Two ends at the far endpoint and one at every other path vertex.
The terminal labels occur exactly once each. -/
theorem ports :
    let m := (commands M z).length
    (ends (emittedPath M z)).Perm
      (0 :: OddPath.T m :: OddPath.T m :: ((List.range (span M z)).map (label M z) ++
        (List.range' 1 (2*m+1)))) := by
  obtain ⟨hw,hl,_⟩ := root_trace M z (v := fun _ => false) rfl
  exact gen_ports (by unfold span; omega) hw hl (label M z)

end SmithOdd.Short.Slots

#print axioms SmithOdd.Short.Slots.ports
#print axioms SmithOdd.Short.Slots.emittedPath_poly
