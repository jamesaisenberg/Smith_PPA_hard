import PathLift

/-! Suppress a passive child while remembering where each of its internal
colors came from. The special role of pin 0 depends on the active row. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
variable {M : Networks} {z : Known} {u t : Color ℕ} {a i : ℕ} {v : Move}

def palette (t : Color ℕ) (i k : ℕ) := t (terminal i k)
def feed (b : Bool) (p : Color ℕ) (k : ℕ) := if k = 0 then b else p k

theorem piece_passive (hi : i ∈ markers M z) (hv : (frame M z).Hole a v)
    (hn : i ≠ v.ring) (hat : (frame M z).Attached a u t)
    (c : Bool) :
    Respects (piece M z i) t ↔ Respects (chain M z i).ring.body
      (Frame.combine (chain M z i).ring (feed c (palette t i)) ((frame M z).row u i)) := by
  rw [piece,_root_.SmithOdd.Tape.rename_respects]
  apply Pairing.respects_congr
  intro x hx
  let C := (chain M z i).ring
  have hb := C.body_bound hx
  by_cases hl : x < C.r
  · rw [Function.comp_apply,row_pin M z i hl,Frame.pin_color _ _ hl,feed,ite_eq_right hb.1.ne']
    rfl
  obtain ⟨k,rfl⟩ : ∃ k, x = C.r+k := ⟨x-C.r,by omega⟩
  have hk : k < (board M z).size i := by rw [← (chain_size M z hi).1]; exact Nat.lt_of_add_lt_add_left hb.2
  have hm := (body_ends C (chain_size M z hi).2
    (by rw [(chain_size M z hi).1]; exact (frame M z).lt17 hi)).mem_iff.mp hx
  have hu : k ∈ untipped C.n := by
    rcases List.mem_append.mp hm with he|he
    · exact (hl (positive_mem.mp he).2).elim
    obtain ⟨l,hh,he⟩ := List.mem_map.mp he
    rwa [← Nat.add_left_cancel he]
  obtain ⟨h1,h2,h3,_⟩ := (untipped_mem ..).mp hu
  have he : (board M z).pos i k ∈ (frame M z).ends :=
    ((frame M z).mem_ends _).mpr (.inr (.inr ⟨((board M z).pos_free ((board M z).child hi) hk).mpr
      ⟨h3.ne',fun h => (board M z).child_ne hi h.1⟩,((frame M z).no_tip hi hk).mpr ⟨h2,h1⟩⟩))
  rw [Function.comp_apply,row_pos,hat _ he,hv.redirect_child hi hk,ite_eq_right (fun h => hn h.1),
    Frame.row_color]
  rfl

theorem shrink (hi : i ∈ markers M z) (hv : (frame M z).Hole a v)
    (hn : i ≠ v.ring) (hat : (frame M z).Attached a u t) (b : Bool) :
    (frame M z).Passive i b u ∧ Respects (piece M z i) t ↔
      let p := feed ((frame M z).row u 0 i) (palette t i)
      Respects (signals M z i b) p ∧ ∀ k < (board M z).size i,
        (frame M z).row u i k = Frame.realized (chain M z i).response b p k := by
  rw [piece_passive hi hv hn hat ((frame M z).row u 0 i)]
  exact row_response M z hi b (feed ((frame M z).row u 0 i) (palette t i)) ((frame M z).row u i)

theorem body_at {C : ChordRing} {k : ℕ} (hx : C.r+k ∈ ends C.body)
    (hl : C.l = 11) (hn : 17 < C.n) :
    k ≠ 17 ∧ k ≠ 11 ∧ 0 < k ∧ k < C.n := by
  rcases List.mem_append.mp ((body_ends C hl hn).mem_iff.mp hx) with h|h
  · have := (positive_mem.mp h).2; omega
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  rw [← Nat.add_left_cancel he]
  exact (untipped_mem ..).mp hj

theorem piece_active {h : Color ℕ} (hv : (frame M z).Hole a v) (hr : v.ring ≠ 0)
    (hat : (frame M z).Attached a u t) (hz : u 0 = h 0)
    (hc : ∀ k < (board M z).size v.ring, (frame M z).row u v.ring k =
      h ((chain M z v.ring).ring.r+k))
    (hp : ∀ j ∈ positive (chain M z v.ring).ring.r, palette t v.ring j = h j) :
    Respects (piece M z v.ring) t ↔ Respects (chain M z v.ring).ring.body
      (h ∘ (chain M z v.ring).ring.redirect v.slot) := by
  let C := (chain M z v.ring).ring
  have hi := ((board M z).mem_rings.mp hv.free.1).resolve_left hr
  obtain ⟨hn,hl⟩ := chain_size M z hi
  rw [piece,_root_.SmithOdd.Tape.rename_respects]
  apply Pairing.respects_congr
  intro x hx
  have hb := C.body_bound hx
  by_cases ht : x < C.r
  · have he : x ≠ C.r+v.slot := by omega
    rw [Function.comp_apply,row_pin M z v.ring ht,Function.comp_apply,ChordRing.redirect,
      ite_eq_right (by simpa only [beq_iff_eq] using he)]
    exact hp x (positive_mem.mpr ⟨hb.1,ht⟩)
  obtain ⟨k,rfl⟩ : ∃ k, x = C.r+k := ⟨x-C.r,by omega⟩
  obtain ⟨h1,h2,h3,hk⟩ := body_at (C := C) hx hl (by rw [hn]; exact (frame M z).lt17 hi)
  rw [hn] at hk
  have he : (board M z).pos v.ring k ∈ (frame M z).ends :=
    ((frame M z).mem_ends _).mpr (.inr (.inr ⟨((board M z).pos_free ((board M z).child hi) hk).mpr
      ⟨h3.ne',fun h => hr h.1⟩,((frame M z).no_tip hi hk).mpr ⟨h2,h1⟩⟩))
  rw [Function.comp_apply,row_pos,hat _ he,hv.redirect_child hi hk,Function.comp_apply,ChordRing.redirect]
  simp only [C,beq_iff_eq,Nat.add_right_inj,true_and]
  split
  · exact hz
  · exact hc k hk

theorem resp_zero (M : Networks) (z : Known) (i : ℕ) (b : Bool) {p : Color ℕ}
    (h : Respects (signals M z i b) p) : p 0 = p 1 :=
  h (0,1) (by simp [signals,ChordCore.target])

theorem whole_iff (M : Networks) (z : Known) (D : Pairing.Wiring) (t : Color ℕ) :
    Respects (skeleton M z ++ D) t ↔
    (Respects (loom M z) t ∧ ∀ i ∈ markers M z, Respects (piece M z i) t) ∧ Respects D t := by
  simp only [skeleton,respects_append]
  simp only [Respects,List.forall_mem_flatMap]

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.shrink
#print axioms SmithOdd.Short.Geometry.piece_active
