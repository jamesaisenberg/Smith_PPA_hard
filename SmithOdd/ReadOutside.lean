module
public import SmithOdd.ReadLabels

/-! Extend the partially open matching at the selector command across
the emitted board with the selector child removed. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing
variable {M : Memory} {P : ReadPlan M} {b g t f o : Color ℕ} {q : Bool} {z : ℕ → Color ℕ}

namespace Interior
variable (h : P.Interior b g q t z)
include h

theorem pivot : t 0 = g 0 := by
  have he : t 0 = P.muted g 0 := h.root.1
  simpa [muted,P.held.nonzero] using he

theorem displaced : t P.y = q := by rw [P.marker.2]; exact h.split.1

theorem child (H : P.Paint g t z o f) {i : ℕ} (hi : i ∈ M.children) (hn : i ≠ P.y) :
    M.scheme.reference.Part i (M.scheme.piece i) (b i) f := by
  obtain ⟨hc,hp⟩ := h.children i hi hn
  apply (M.scheme.part_iff hi (b i) f).mpr
  rw [H.name hi hn]
  refine ⟨((M.word i).colors_congr (fun _ _ => rfl) (H.child i hi)).mpr hc,?_⟩
  intro u v huv hv hw
  exact (H.child i hi _ (lt_trans huv hv)).trans
    ((hp u v huv hv hw).trans (H.child i hi _ hv).symm)

theorem root_wires (H : P.Paint g t z (P.muted g) f) :
    Respects (M.scheme.piece 0) f := by
  have he (u : ℕ) : f (M.scheme.name 0 u) = P.muted g u := by
    by_cases hu : u = 0
    · subst u; simp [Scheme.name,Board.parent,H.zero,muted,P.held.nonzero]
    simp [Scheme.name,hu,H.out]
  have hc : (M.word 0).Colors (P.muted g) t := M.root_word.symm ▸ h.root
  exact (((M.word 0).wire_iff (M.scheme.loc 0) (M.scheme.name 0) f).mpr
    (((M.word 0).colors_congr (fun u _ => he u) H.location).mpr hc)).2

theorem bare (H : P.Paint g t z (P.muted g) f) (hg : Respects M.fixed g) :
    Respects (M.scheme.bare P.y) f := by
  rw [Scheme.bare,respects_append,Memory.flat_colors]
  refine ⟨H.fixed hg,?_⟩
  intro i hi
  have hd : (0 :: M.scheme.children).Nodup :=
    List.nodup_cons.mpr ⟨fun hx => M.scheme.child_ne hx rfl,M.distinct⟩
  have hn : i ≠ P.y := fun e => hd.not_mem_erase (e ▸ hi)
  rcases List.mem_cons.mp ((List.mem_erase_of_ne hn).mp hi) with rfl|hc
  · exact h.root_wires H
  · exact (h.child H hc hn).1

theorem root_ring (H : P.Paint g t z o f) :
    Ring.Uniform (M.word 0).size (M.scheme.shape.board.pos 0)
      (Ring.exitRow (M.word 0).size P.y) f := by
  have hj := P.marker.2
  have hk : P.k < (M.word 0).cmds.length := by rw [M.root_word]; exact P.marker.1
  have hs : Tape.Split (M.word 0).cmds.length P.k q t := by rw [M.root_word]; exact h.split
  unfold Tape.Split at hs
  rw [← hj] at hs
  intro u v huv hv hw
  rw [H.root _ (lt_trans huv hv),H.root _ hv]
  rcases hw with ⟨rfl,rfl⟩|hw
  · rw [ite_eq_right P.ne.symm,ite_eq_left rfl,h.pivot]
  have hn : u ≠ P.y ∧ v ≠ P.y := by
    unfold Ring.intact Ring.bridged Word.size ringSize at hw
    split_ifs at hw <;> omega
  rw [ite_eq_right hn.1,ite_eq_right hn.2]
  exact hs.2 u v huv hv hw

end Interior

theorem extend (h : P.Row b g q) :
    ∃ f, M.scheme.reference.Rest P.y P.site.exteriorWires ⟨P.y,1⟩ b f ∧
      f 0 = g 0 ∧ (∀ i, f (P.pins i) = P.pinsAt g q i) ∧
      ((∀ x, M.scheme.reference.Outside P.y x → f x = f 0) → M.Uniform g q) := by
  obtain ⟨t,z,ht⟩ := P.fill h
  obtain ⟨f,f',H,H',he⟩ := P.paint g t z
  refine ⟨f,⟨?_,?_,?_⟩,H.zero,H.contacts ht.displaced,H.visible ht.displaced⟩
  · apply respects_append.mpr
    refine ⟨Raw.agree_on_ends ?_ he,H.bridges⟩
    exact fun e hm => ht.bare H' h.fixed e (P.delegate.mem_iff.mpr (List.mem_append_right _ hm))
  · intro i hi hn
    rcases M.scheme.shape.board.mem_rings.mp hi with rfl|hc
    · change f 0 = f (M.scheme.shape.board.pos 0 0)
      rw [H.zero,H.root _ (M.scheme.shape.board.zero_lt M.scheme.shape.board.root),ite_eq_right P.ne.symm,ht.pivot]
    exact (ht.child H hc hn).2.1.symm
  · intro i hi hn
    rw [Move.atRing,ite_eq_right hn]
    rcases M.scheme.shape.board.mem_rings.mp hi with rfl|hc
    · rw [ite_eq_left rfl,Mode.rowAt,ite_eq_right P.ne]
      exact ht.root_ring H
    rw [ite_eq_right (M.scheme.child_ne hc)]
    exact (ht.child H hc hn).2.2

theorem shows_presents (hp : P.Shows) : P.Presents := by
  intro b
  obtain ⟨a,t,x,h⟩ := hp b
  refine ⟨a,t,x,?_⟩
  intro v hv
  obtain ⟨g,q,hr,hb,hu⟩ := h v hv
  obtain ⟨f,hf,h0,hi,hc⟩ := extend hr
  refine ⟨f,hf,⟨h0.trans (hb _ P.chain.ring.many),?_⟩,?_⟩
  · intro i hmem
    exact (hi i).trans (hb i (positive_mem.mp hmem).2)
  · intro hh i hil
    exact (hu (hc hh) i hil).trans h0.symm

theorem active (hp : P.Shows) : P.site.Covered := P.covered (shows_presents hp)

end SmithOdd.Hub.ReadPlan
