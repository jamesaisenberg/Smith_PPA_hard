module
public import SmithOdd.HubAcceptance

/-! A report carries only the exit coordinates and passive phase bits.
The bit read at the entry of each active ring is always zero. -/
@[expose] public section

namespace SmithOdd.Hub
open Cslib.Complexity Turing.MultiTapeTM

abbrev Report := (ℕ × ℕ) × List Bool
abbrev encReport := encProd (encProd encNat encNat) (encList encBool)

namespace Move

def report (d : Move) (B : Board) (b : ℕ → Bool) : Report :=
  ((d.ring,d.slot),B.rings.map (fun i => if d.atRing i = 0 then b i else false))

theorem report_eq_iff {d e : Move} {B : Board} (hd : d.Free B) (he : e.Free B)
    (b c : ℕ → Bool) :
    d.report B b = e.report B c ↔ state (d.write B b) = state (e.write B c) := by
  rw [state_eq_iff hd he b c]
  constructor
  · intro h
    have hde : d = e := by
      have hx : (d.ring,d.slot) = (e.ring,e.slot) := congrArg Prod.fst h
      cases d; cases e
      simp_all
    subst e
    refine ⟨rfl,?_⟩
    intro i hi hz
    have hm := congrArg Prod.snd h
    simp only [report] at hm
    have hh := List.map_inj_left.mp hm i hi
    simpa [hz] using hh
  · rintro ⟨rfl,hs⟩
    unfold report
    congr 1
    exact List.map_congr_left fun i hi => by split <;> first | exact hs _ hi (by assumption) | rfl

theorem marks_zero (d : Move) (b : ℕ → Bool) (i : ℕ) :
    (d.marks b).bit i 0 = if d.atRing i = 0 then b i else false := by
  by_cases h : d.atRing i = 0
  · simp [marks,bits,h]
  · simp [marks,bits,h,Ring.forced,Nat.pos_of_ne_zero h]

end Move

namespace Board

variable (B : Board)

def decode (c : Code) : Report :=
  ((B.positions.filter (fun d => decide (Paired.port (B.point d) = c.1))).getD 0 (0,0),
    B.rings.map (fun i => (B.read c).bit i 0))

theorem decode_move {d : Move} (hd : d.Free B) (c : Code)
    (h : c.1 = Paired.port (d.label B)) :
    (B.decode c).1 = (d.ring,d.slot) := by
  let test := fun k => decide (Paired.port (B.point k) = c.1)
  have he (i k : ℕ) (hi : i ∈ B.rings) (hk : k < B.size i) :
      test (i,k) = true ↔ d.slot ≠ 0 ∧ i = d.ring ∧ k = d.slot := by
    unfold test point
    rw [decide_eq_true_eq,h,Paired.port_inj,Move.label]
    by_cases h0 : d.slot = 0
    · simp [h0]
    rw [ite_eq_right h0,B.pos_eq hi hk hd.1 hd.2.1,and_iff_right h0]
  change (B.positions.filter test).getD 0 (0,0) = _
  cases hh : B.positions.filter test with
  | nil =>
    have hz : d.slot = 0 := by_contra fun hn =>
      List.filter_eq_nil_iff.mp hh _ (B.mem_positions.mpr ⟨hd.1,hd.2.1⟩)
        ((he _ _ hd.1 hd.2.1).mpr ⟨hn,rfl,rfl⟩)
    rw [List.getD_nil,hz,hd.2.2.1 hz]
  | cons x l =>
    obtain ⟨i,k⟩ := x
    have hx : (i,k) ∈ B.positions.filter test := hh.symm ▸ List.mem_cons_self
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hx
    obtain ⟨hi,hk⟩ := B.mem_positions.mp hm
    obtain ⟨_,h1,h2⟩ := (he _ _ hi hk).mp ht
    rw [List.getD_cons_zero,h1,h2]

theorem decode_eq {d : Move} (hd : d.Free B) (c : Code) (b : ℕ → Bool)
    (h : state c = state (d.write B b)) :
    B.decode c = d.report B b := by
  apply Prod.ext
  · exact B.decode_move hd c (congrArg State.port h)
  · simp only [decode,Move.report]
    apply List.map_congr_left
    intro i hi
    have hm := B.records_write (d.label B) (d.marks b)
    have hh := hm.horiz i hi 0 (B.zero_lt hi)
    change (state (d.write B b)).missing _ _ ↔ _ at hh
    rw [← h,d.marks_zero] at hh
    rw [Bool.eq_iff_iff,← hh]
    exact Graph.adjBool_eq_true_iff _ _ _

end Board

/-- The input compiler describes a board and one accepted phase choice. -/
structure Program (α : Type) where
  board : α → Paired
  start : α → Move
  bits : α → ℕ → Bool
  valid : ∀ x, (start x).Valid (board x).B
  accepted : ∀ x, (board x).Accepts (start x) (bits x)

namespace Program

variable {α : Type} (C : Program α)

def family : Family α where
  wires x := (C.board x).wiring
  initial x := (C.start x).write (C.board x).B (C.bits x)
  valid x := ((C.board x).valid_write_iff (C.valid x).1 _).mpr ⟨C.valid x,C.accepted x⟩

def initial (x : α) := (C.start x).report (C.board x).B (C.bits x)

def Answer (x : α) (w : Report) :=
  w ≠ C.initial x ∧ ∃ d : Move, ∃ b, d.Valid (C.board x).B ∧ (C.board x).Accepts d b ∧
    w = d.report (C.board x).B b

theorem sound {x : α} {c : Code} (h : C.family.New x (state c)) :
    C.Answer x ((C.board x).B.decode c) := by
  obtain ⟨d,b,hd,ha,he⟩ := (C.board x).classify_state h.1
  have hrep := (C.board x).B.decode_eq hd.1 c b he
  refine ⟨fun hn => h.2 ?_,d,b,hd,ha,hrep⟩
  exact he.trans ((Move.report_eq_iff hd.1 (C.valid x).1 _ _).mp (hrep.symm.trans hn))

theorem complete {x : α} {w : Report} (h : C.Answer x w) :
    ∃ r, C.family.New x r := by
  obtain ⟨hn,d,b,hd,ha,rfl⟩ := h
  exact ⟨_,((C.board x).valid_write_iff hd.1 b).mpr ⟨hd,ha⟩,
    fun he => hn ((Move.report_eq_iff hd.1 (C.valid x).1 b (C.bits x)).mpr he)⟩

end Program
end SmithOdd.Hub
