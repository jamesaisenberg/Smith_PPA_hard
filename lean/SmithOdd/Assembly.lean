module
public import SmithOdd.Represent
public import SmithOdd.HubAssembly
public import SmithOdd.Oriented

/-! Assemble a root word and its storage words. At a hidden root slot
the wire runs to a fresh junction instead. The parent link, installed
by the board, connects that slot to the entry of the child. -/

@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

namespace Word
variable (w : Word)

abbrev inner := stateAt (step w.W w.first) w.cmds
abbrev head := partner 0 w.W

theorem spec : Tape.Program 0 w.head (target w.cmds) w.cmds.length w.inner
    w.W (finalState w.W w.first w.cmds w.last) :=
  program w.initial w.legal w.final

theorem colors_congr {z f u g : Color ℕ}
    (hz : ∀ i < w.n, z i = f i) (hu : ∀ i < w.size, u i = g i) :
    w.Colors z u ↔ w.Colors f g := by
  have hm := middle_matches w.initial w.legal
  have hn := target_bound w.initial w.spec.first
  have h0 := w.pos
  have he := Tape.closed_congr (p := 0) (x := w.head) (a := target w.cmds)
    (M := w.inner) (f := z) (m := w.cmds.length) (fun i hi => (w.spec.middle i hi).ne) hu
  apply he.trans
  change w.Colors z g ↔ w.Colors f g
  have aux {j : ℕ} {u v : Color ℕ} (he : ∀ i < w.n, u i = v i)
      (hj : j ≤ w.cmds.length) :
      Tape.Fixed 0 (target w.cmds) w.inner j u (Tape.body g) ↔
      Tape.Fixed 0 (target w.cmds) w.inner j v (Tape.body g) := by
    induction j generalizing u v with
    | zero =>
      rw [Tape.Fixed,Tape.Fixed]
      apply respects_congr
      intro i hi
      by_cases h : i = 0
      · simp [h]
      · simp [h,he _ ((hm 0).mem.mp hi)]
    | succ j ih =>
      have ha := target_bound (hm _) (w.spec.middle j (by omega))
      rw [Tape.Fixed,Tape.Fixed,he _ ha]
      apply and_congr_right
      intro _
      apply ih _ (by omega)
      intro i hi
      by_cases h : i = target w.cmds j <;> simp [h,he i hi]
  unfold Colors Tape.Closed
  rw [hz _ h0,hz _ hn]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => aux ?_ le_rfl
  intro i hi
  by_cases h : i = w.head <;> simp [h,hz _ hi]

theorem row_anchor {k : ℕ} (hk : k ≤ w.cmds.length + 3) {f g : Color ℕ} {c : Bool}
    (hc : w.Colors f g) (hg : Tape.Phase w.cmds.length k g)
    (hf : ∀ v < w.n, f v = c) : ∀ i < w.size, g i = c := by
  let z := fun i => if i < w.n then f i else c
  have hz (i : ℕ) (hi : i < w.n) : z i = f i := by simp [z,hi]
  have hs := (w.colors_congr hz (fun _ _ => rfl)).mpr hc
  exact (w.spec.realizes_row hk).2 _ c hs hg (fun v => by simpa [z] using hf v)
end Word
namespace Word
variable (w : Word)

theorem split_anchor {k : ℕ} (hk : k < w.cmds.length) {f g : Color ℕ} {c q : Bool}
    (hc : w.Colors f g) (hg : Tape.Split w.cmds.length k q g)
    (hf : ∀ v < w.n, f v = c) (hq : q = c) : ∀ i < w.size, g i = c := by
  let z := fun i => if i < w.n then f i else c
  have hz (i : ℕ) (hi : i < w.n) : z i = f i := by simp [z,hi]
  have hs := (w.colors_congr hz (fun _ _ => rfl)).mpr hc
  exact (w.spec.split_spec hk).2 _ c hs hg (fun v => by simpa [z] using hf v) hq

def endIndex (b : Bool) := if b then 0 else w.cmds.length+3

theorem end_bound (b : Bool) : w.endIndex b ≤ w.cmds.length+3 := by
  unfold endIndex; split <;> omega

theorem passive_row (b : Bool) :
    Mode.rowAt w.size 0 b = Ring.row w.size (2*w.endIndex b) := by
  unfold Mode.rowAt endIndex size ringSize
  cases b <;> simp [Nat.mul_add]

theorem end_display (b : Bool) :
    w.row (w.endIndex b) = if b then w.W else finalState w.W w.first w.cmds w.last := by
  cases b <;> simp [row,displayed,Tape.atRow,endIndex]

end Word

namespace Collection
variable (C : Collection)

def base := 0 :: ends C.bridges

/-- The child at j receives its pivot from the root slot j. A duplicate
of the former leg runs to the child's dummy. The base includes both ends
of each bridge and the auxiliary entry. -/
structure Routed : Prop extends C.WellPlaced where
  terminals : ∀ i ∈ C.S.board.rings, ∀ u < (C.word i).n, u ≠ 0 → C.name i u ∈ C.base
  fixed : ∀ u ∈ ends C.fixed, u ∈ C.base
  proxy : ∀ j ∈ C.S.children, C.loc 0 j ∈ C.base
  direct : ∀ i ∈ C.S.board.rings, ∀ k < (C.word i).size,
    ¬ (i = 0 ∧ k ∈ C.S.children) → C.loc i k = C.S.board.pos i k
  hidden : ∀ j ∈ C.S.children, ∃ k < (C.word 0).cmds.length, j = 2*k+3
  dummy : ∀ f, Respects C.bridges f → ∀ j ∈ C.S.children, f (C.loc 0 j) = f (C.name j 1)
  idle : ∀ j ∈ C.S.children, ∀ b f, Respects ((C.word j).row ((C.word j).endIndex b)) f →
    f 0 = f 1
  hasDummy : ∀ j ∈ C.S.children, 1 < (C.word j).n

/-- An ordinary row for every ring, except at a hidden command, where
the root is left open at the split. -/
def localRow (d : Move) (b : ℕ → Bool) (r i : ℕ) :=
  if i = d.ring then r else (C.word i).endIndex (b i)

def trials (d : Move) (b : ℕ → Bool) (r i : ℕ) :=
  if i = d.ring then Ring.row (C.word i).size (2*r)
  else Mode.rowAt (C.word i).size (d.atRing i) (b i)

def Run (d : Move) (b : ℕ → Bool) (r : ℕ) :=
  ∀ f, Respects (C.fixed ++ C.bridges) f →
    (∀ i ∈ C.S.board.rings, (C.word i).Colors (f ∘ C.name i) (f ∘ C.loc i)) →
    (∀ i ∈ C.S.board.rings, Ring.Uniform (C.word i).size (C.S.board.pos i)
      (C.trials d b r i) f) →
    Within (C.S.board.core.vertices ++ ends C.bridges) f (f 0)

variable {d : Move} {b : ℕ → Bool} {r : ℕ}

theorem run_iff (h : C.WellPlaced) (hd : d.Valid C.S.board) :
    C.Run d b r ↔ (C.raw h).Env d b d.ring (Ring.row (C.word d.ring).size (2*r)) := by
  have hs (i : ℕ) (hi : i ∈ C.S.board.rings) : (C.word i).size = (C.raw h).B.size i :=
    C.lengths _ hi
  have hf (f : Color ℕ) : Respects (C.raw h).fixed f ↔
      Respects (C.fixed ++ C.bridges) f ∧
      ∀ i ∈ C.S.board.rings, (C.word i).Colors (f ∘ C.name i) (f ∘ C.loc i) :=
    (C.raw h).fixed_iff.trans (C.respects_iff f)
  have hc (f : Color ℕ) : Within (C.raw h).contacts f (f 0) ↔
      Within (C.S.board.core.vertices ++ ends C.bridges) f (f 0) := by
    unfold Within
    simp only [Raw.contacts,List.mem_append]
    exact forall_congr' fun _ => by rw [or_comm]; rfl
  constructor
  · intro ha f he hr hi
    obtain ⟨hw,ht⟩ := (hf f).mp he
    apply (hc f).mpr
    refine ha f hw ht ?_
    intro i hm
    unfold trials
    split
    · subst i; rw [hs _ hm] at hi ⊢; exact hi
    · rw [hs _ hm]; exact hr _ hm (by assumption)
  · intro ha f hw ht hr
    apply (hc f).mp
    refine ha f ((hf f).mpr ⟨hw,ht⟩) ?_ ?_
    · intro i hi hn
      have he := hr _ hi
      rwa [trials,ite_eq_right hn,hs _ hi] at he
    · have he := hr _ hd.1.1
      rw [trials,ite_eq_left rfl] at he
      rw [← hs _ hd.1.1]
      exact he


theorem active (h : C.WellPlaced) (hd : d.Valid C.S.board) {k : ℕ}
    (hk : d.slot = 2*k+1) :
    C.Accept d b ↔ ¬ (C.Run d b k ↔ C.Run d b (k+1)) := by
  rw [← C.accept_iff h, (C.raw h).active_iff hd _ (by omega),
    C.run_iff h hd,C.run_iff h hd,hk,Nat.add_sub_cancel,
    show 2*k+1+1=2*(k+1) by omega,C.lengths _ hd.1.1]
  rfl

theorem idle_iff (b : ℕ → Bool) :
    C.Accept ⟨0,0⟩ b ↔ C.Run ⟨0,0⟩ b ((C.word 0).endIndex (b 0)) := by
  have he (i : ℕ) : C.trials ⟨0,0⟩ b ((C.word 0).endIndex (b 0)) i =
      Mode.rowAt (C.word i).size ((⟨0,0⟩ : Move).atRing i) (b i) := by
    unfold trials
    split
    · subst i; exact ((C.word 0).passive_row _).symm
    · rfl
  simp only [Accept,Run,he]

theorem trial_child {i : ℕ} (hi : i ∈ C.S.children) :
    C.trials d b r i = Ring.row (C.word i).size (2*C.localRow d b r i) := by
  unfold trials localRow
  split
  · rfl
  next hij =>
    have hz : d.atRing i = 0 := by simp [Move.atRing,hij,C.S.board.child_ne hi]
    rw [hz,(C.word i).passive_row]

theorem trial_root (hd : d.ring = 0) :
    C.trials d b r 0 = Ring.row (C.word 0).size (2*r) := by simp [trials,hd]

theorem trial_hidden (hd : d.ring ≠ 0) :
    C.trials d b r 0 = Ring.exitRow (C.word 0).size d.ring := by
  simp [trials,Mode.rowAt,Move.atRing,hd,Ne.symm hd]

theorem local_bound (hr : r ≤ (C.word d.ring).cmds.length+3) (i : ℕ) :
    C.localRow d b r i ≤ (C.word i).cmds.length+3 := by
  unfold localRow
  split
  · subst i; exact hr
  · exact (C.word i).end_bound _

theorem length_eq {i : ℕ} (hi : i ∈ C.S.board.rings) :
    (C.word i).size = C.S.board.size i := C.lengths i hi

theorem pivot_eq {i : ℕ} (hi : i ∈ C.S.children) :
    C.name i 0 = C.S.board.pos 0 i := by
  rw [C.pivot i (C.S.board.child hi),Board.parent,ite_eq_right (C.S.board.child_ne hi)]

end Collection
end SmithOdd.Hub
