module
public import SmithOdd.HubPhases

/-! Exact acceptance on a board by Boolean colorings. A passive ring
keeps one alternating phase, an active ring keeps the two-gap pattern. -/
@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity

namespace Move

variable {d e : Move} {B : Board}

theorem Free.label_eq (hd : d.Free B) (he : e.Free B) (h : d.label B = e.label B) : d = e := by
  have hz := hd.2.2.1
  have hz' := he.2.2.1
  have h1 := B.pos_ne d.ring d.slot
  have h2 := B.pos_ne e.ring e.slot
  have h3 := B.pos_eq hd.1 hd.2.1 he.1 he.2.1
  unfold label at h
  cases d; cases e
  grind

def Same (d : Move) (B : Board) (b c : ℕ → Bool) :=
  ∀ i ∈ B.rings, d.atRing i = 0 → b i = c i

def write (d : Move) (B : Board) (b : ℕ → Bool) : Code :=
  B.write (d.label B) (d.marks b)

theorem state_eq_iff (hd : d.Free B) (he : e.Free B) (b c : ℕ → Bool) :
    state (d.write B b) = state (e.write B c) ↔ d = e ∧ d.Same B b c := by
  constructor
  · intro h
    have hl : Paired.port (d.label B) = Paired.port (e.label B) := congrArg State.port h
    obtain rfl := hd.label_eq he (Paired.port_inj.mp hl)
    refine ⟨rfl,?_⟩
    intro i hi hz
    have hb := (B.records_write (d.label B) (d.marks b)).horiz _ hi _ (B.zero_lt hi)
    have hc := (B.records_write (d.label B) (d.marks c)).horiz _ hi _ (B.zero_lt hi)
    change (state (d.write B b)).missing _ _ ↔ _ at hb
    rw [h] at hb
    have eq := hb.symm.trans hc
    rw [Bool.eq_iff_iff]
    simpa [marks,bits,hz] using eq
  · rintro ⟨rfl,hs⟩
    have hm := (B.records_write (d.label B) (d.marks b)).equal
      (B.records_write (d.label B) (d.marks c))
    refine congrArg (State.mk (Paired.port (d.label B))) (hm ?_ (fun _ _ => rfl))
    intro i hi k _
    by_cases hz : d.atRing i = 0
    · simp [marks,bits,hz,hs _ hi hz]
    · simp [marks,bits,hz]

end Move

namespace Paired

variable (P : Paired)

def endAt (a x : ℕ) : ℕ := if x = a then 0 else x

structure Respects (a : ℕ) (t : Marks) (f : ℕ → Bool) : Prop where
  horiz : ∀ i ∈ P.B.rings, ∀ k < P.B.size i, t.bit i k = false →
    f (P.B.pos i k) = f (P.B.pos i (P.B.next i k))
  vert : ∀ i ∈ P.B.rings, t.link i = false → f (P.B.parent i) = f (P.B.pos i 0)
  wires : ∀ x ∈ P.B.free, f (endAt a x) = f (endAt a (P.mate x))

def Accepts (d : Move) (b : ℕ → Bool) :=
  ∀ f, P.Respects (d.label P.B) (d.marks b) f →
    ∀ x ∈ P.B.core.vertices, ∀ y ∈ P.B.core.vertices, f x = f y

variable {P} {t : Marks} {m : ℕ → ℕ → Prop} {d : Move}

theorem tie_port (P : Paired) (a x : ℕ) :
    P.wiring.layout.tie (port a) (port x) = endAt a x := by
  change (if port x = port a then 0 else base (port x)) = _
  simp [endAt]

theorem mate_port (P : Paired) (x : ℕ) :
    P.wiring.layout.mate (port x) = port (P.mate x) := by
  change port (P.mate (base (port x))) = _
  rw [base_port]

theorem respects_iff (h : P.B.Records t m) (a : ℕ) (f : ℕ → Bool) :
    P.wiring.layout.CoreRespects (port a) m f ↔ P.Respects a t f := by
  constructor
  · rintro ⟨hi,hp⟩
    constructor
    · intro i hir k hk h0
      have hx := P.B.pos_mem hir hk
      have hy := P.B.pos_mem hir (P.B.next_lt hk)
      apply hi _ (P.layout_core.mpr hx) _ (P.layout_core.mpr hy)
        ((P.layout_adj hx hy).mpr (P.B.ring_adj hir hk))
      simp [h.horiz _ hir _ hk,h0]
    · intro i hir h0
      have hx := P.B.parent_mem hir
      have hy := P.B.pos_mem hir (P.B.zero_lt hir)
      apply hi _ (P.layout_core.mpr hx) _ (P.layout_core.mpr hy)
        ((P.layout_adj hx hy).mpr (P.B.link_adj hir))
      simp [h.vert _ hir,h0]
    · intro x hx
      simpa only [P.mate_port,P.tie_port] using hp _ (P.layout_ports.mpr hx)
  · intro hr
    constructor
    · have step {x y : ℕ} (he : (x,y) ∈ P.B.core.edges) (hn : ¬m x y) : f x = f y := by
        rcases (P.B.has_edge _ _).mp he with ⟨i,hi,k,hk,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
        · exact hr.horiz _ hi _ hk (Bool.not_eq_true _ |>.mp (mt (h.horiz _ hi _ hk).mpr hn))
        · exact hr.vert _ hi (Bool.not_eq_true _ |>.mp (mt (h.vert _ hi).mpr hn))
      intro x hx y hy hxy hn
      have ha := (P.layout_adj (P.layout_core.mp hx) (P.layout_core.mp hy)).mp hxy
      rcases (Graph.toSimpleGraph_adj.mp ha).2 with he|he
      · exact step he hn
      · exact (step he (mt h.symm hn)).symm
    · intro z hz
      have hz' : z ∈ P.ports := List.mem_toFinset.mp hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz'
      rw [P.mate_port,P.tie_port,P.tie_port]
      exact hr.wires x hx

theorem accepts_iff (P : Paired) (d : Move) (b : ℕ → Bool) :
    P.Accepts d b ↔ P.wiring.layout.CoreJoined (port (d.label P.B))
      (state (d.write P.B b)).missing := by
  have h := P.B.records_write (d.label P.B) (d.marks b)
  unfold Accepts Layout.CoreJoined
  simp only [Move.write, P.layout_core, P.respects_iff h]

theorem valid_write_iff (P : Paired) (hd : d.Free P.B) (b : ℕ → Bool) :
    (state (d.write P.B b)).Valid P.wiring.layout ↔ d.Valid P.B ∧ P.Accepts d b := by
  have hr := P.B.records_write (d.label P.B) (d.marks b)
  have he : P.wiring.layout.attach (port (d.label P.B)) = d.label P.B := base_port _
  change port (d.label P.B) ∈ P.wiring.layout.ports ∧
    P.wiring.layout.MatchingExcept (state (d.write P.B b)).missing
      (P.wiring.layout.attach (port (d.label P.B))) ∧
    P.wiring.layout.CoreJoined (port (d.label P.B)) _ ↔ _
  rw [he,← P.accepts_iff d b,P.layout_ports, and_iff_right hd.mem,Move.write,rules_iff hd.mem hr]
  exact and_congr_left fun _ => ⟨fun h => h.valid hd,fun h => Board.marks_rules h b⟩

theorem classify_state (P : Paired) {r : State} (hv : r.Valid P.wiring.layout) :
    ∃ d : Move, ∃ b, d.Valid P.B ∧ P.Accepts d b ∧ r = state (d.write P.B b) := by
  have hp : r.port ∈ P.ports := List.mem_toFinset.mp hv.1
  obtain ⟨a,ha,hz⟩ := List.mem_map.mp hp
  obtain ⟨d,hd,rfl⟩ := Move.exists_move ha
  obtain ⟨c,hc⟩ := P.wiring.has_code hv
  have hm := hv.2.1
  rw [← hz] at hm
  change P.wiring.layout.MatchingExcept r.missing (base (port (d.label P.B))) at hm
  rw [base_port] at hm
  have hrec : P.B.Records (P.B.read c) r.missing := by
    rw [← hc]
    apply P.B.records_read
    rw [hc]
    intro x y h
    obtain ⟨hx,hy,he⟩ := hm.internal h
    exact (P.layout_adj (P.layout_core.mp hx) (P.layout_core.mp hy)).mp he
  have hr := (rules_iff hd.mem hrec).mp hm
  let b := fun i => (P.B.read c).bit i 0
  have he : r = state (d.write P.B b) := by
    have hmiss := hrec.equal (P.B.records_write (d.label P.B) (d.marks b))
      (fun _ hi => hr.bits hd hi) (fun _ hi => hr.links hd hi)
    exact congrArg₂ State.mk hz.symm hmiss
  exact ⟨d,b,hr.valid hd,((P.valid_write_iff hd b).mp (he ▸ hv)).2,he⟩

end Paired
end SmithOdd.Hub
