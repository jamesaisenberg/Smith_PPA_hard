module
public import SmithOdd.HubPairs

/-! Interface for programs whose ring wires still have internal junctions.
One accepted initial configuration suffices to certify that none of the
wire contractions loses a closed component. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

structure Raw where
  shape : Shape
  wires : Pairing.Wiring
  bridges : Pairing.Wiring
  layout : Pairing.Layout shape.board.free wires bridges
  fresh : ∀ i ∈ ends bridges, i ∉ shape.board.core.vertices

namespace Raw
variable (R : Raw) {d : Move} {b : ℕ → Bool}

abbrev B := R.shape.board

structure Rows (d : Move) (b : ℕ → Bool) (f : Color ℕ) : Prop where
  ring : ∀ i ∈ R.B.rings, Ring.Uniform (R.B.size i) (R.B.pos i)
    (Mode.rowAt (R.B.size i) (d.atRing i) (b i)) f
  links : ∀ i ∈ R.B.rings, f (R.B.parent i) = f (R.B.pos i 0)

def Accept (d : Move) (b : ℕ → Bool) : Prop :=
  ∀ f, R.Rows d b f → Respects (R.wires ++ R.bridges) f →
    Within (R.B.core.vertices ++ ends (R.wires ++ R.bridges)) f (f 0)

theorem Rows.congr {R : Raw} {f g : Color ℕ} (h : R.Rows d b f)
    (he : ∀ i ∈ R.B.core.vertices, g i = f i) : R.Rows d b g := by
  constructor
  · intro i hi k l hkl hl hr
    rw [he _ (R.B.pos_mem hi (by omega : k < R.B.size i)),he _ (R.B.pos_mem hi hl)]
    exact h.ring i hi k l hkl hl hr
  · intro i hi
    rw [he _ (R.B.parent_mem hi),he _ (R.B.pos_mem hi (R.B.zero_lt hi))]
    exact h.links i hi

theorem end_core (i : ℕ) (hi : i ∈ ends (R.wires ++ R.bridges)) (hc : i ∈ R.B.core.vertices) :
    i ∈ R.B.free := by
  rw [ends_append,List.mem_append,R.layout.cover.mem_iff,List.mem_append] at hi
  have hn := fun h => R.fresh i h hc
  tauto

theorem clean (h : R.Accept d b) : ¬ Detached R.B.free (R.wires ++ R.bridges) := by
  rintro ⟨f,hf,h0,i,hi,hi'⟩
  let g : Color ℕ := fun x => if x ∈ R.B.core.vertices then false else f x
  have ha : R.Rows d b (fun _ => false) := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩
  have hg : R.Rows d b g := ha.congr (fun x hx => by simp [g,hx])
  have he (x : ℕ) (hx : x ∈ ends (R.wires ++ R.bridges)) : g x = f x := by
    unfold g
    split
    · exact (h0 x (R.end_core x hx (by assumption))).symm
    · rfl
  have hw : Respects (R.wires ++ R.bridges) g := by
    intro e hm
    rw [he _ (List.mem_flatMap.mpr ⟨_,hm,by simp⟩),he _ (List.mem_flatMap.mpr ⟨_,hm,by simp⟩)]
    exact hf e hm
  have ht := h g hg hw i (List.mem_append_right _ hi)
  rw [he i hi,hi'] at ht
  simp [g] at ht

variable {d₀ : Move} {b₀ : ℕ → Bool}

theorem projects (h : R.Accept d₀ b₀) :
    Projects R.B.free (R.wires ++ R.bridges) (compress R.wires R.bridges) :=
  (compress_spec R.layout (R.clean h)).1

def paired (h : R.Accept d₀ b₀) :=
  Pairs.paired (Pairs.covers_of_perm (R.projects h).cover)

/-- Extension from the free contacts can be chosen to fix the entire core. -/
theorem extend (h : R.Accept d₀ b₀) {f : Color ℕ}
    (hw : ∀ x ∈ R.B.free, f x = f ((R.paired h).mate x)) :
    ∃ g, Respects (R.wires ++ R.bridges) g ∧ ∀ i ∈ R.B.core.vertices, g i = f i := by
  have hr := (Pairs.respects_iff (Pairs.covers_of_perm (R.projects h).cover) f).mpr hw
  obtain ⟨g,hg,he⟩ := (R.projects h).extend f hr
  let t := fun i => if i ∈ R.B.core.vertices then f i else g i
  have ht (i : ℕ) (hi : i ∈ ends (R.wires ++ R.bridges)) : t i = g i := by
    unfold t
    split
    · exact (he _ (R.end_core _ hi (by assumption))).symm
    · rfl
  refine ⟨t,?_,fun i hi => by simp [t,hi]⟩
  intro e hm
  rw [ht _ (List.mem_flatMap.mpr ⟨_,hm,by simp⟩),ht _ (List.mem_flatMap.mpr ⟨_,hm,by simp⟩)]
  exact hg e hm

theorem accept_iff (h : R.Accept d₀ b₀) (hd : d.Valid R.B) :
    (R.paired h).Accepts d b ↔ R.Accept d b := by
  rw [Paired.accepts_outside hd]
  constructor
  · intro ha f hr hw
    have he : (R.paired h).Exterior d b f :=
      ⟨hr.ring,hr.links,(Pairs.respects_iff (Pairs.covers_of_perm (R.projects h).cover) f).mp
        ((R.projects h).restrict f hw)⟩
    have hc : Within R.B.core.vertices f (f 0) :=
      fun i hi => ha f he i hi 0 R.B.zero_core
    intro i hi
    exact (List.mem_append.mp hi).elim (hc i) ((R.projects h).anchor f _ hw
      (fun j hj => hc j (R.B.free_core hj)) i)
  · intro ha f he x hx y hy
    obtain ⟨g,hg,hgf⟩ := R.extend h he.wires
    have hr : R.Rows d b f := ⟨he.ring,he.links⟩
    have ht := ha g (hr.congr hgf) hg
    rw [← hgf _ hx,← hgf _ hy]
    exact (ht x (List.mem_append_left _ hx)).trans (ht y (List.mem_append_left _ hy)).symm

end Raw

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

structure Plan (α : Type) where
  raw : α → Raw
  start : α → Move
  bits : α → ℕ → Bool
  valid : ∀ x, (start x).Valid (raw x).B
  accepted : ∀ x, (raw x).Accept (start x) (bits x)

namespace Plan

variable {α : Type} {enc : α ↪ List Bool} (C : Plan α)

def program : Program α where
  board x := (C.raw x).paired (C.accepted x)
  start := C.start
  bits := C.bits
  valid := C.valid
  accepted x := ((C.raw x).accept_iff (C.accepted x) (C.valid x)).mpr (C.accepted x)

def Answer (x : α) (r : Report) :=
  r ≠ (C.start x).report (C.raw x).B (C.bits x) ∧
  ∃ d b, d.Valid (C.raw x).B ∧ (C.raw x).Accept d b ∧ r = d.report (C.raw x).B b

theorem answer_iff (x : α) (r : Report) : C.program.Answer x r ↔ C.Answer x r := by
  apply and_congr_right
  intro _
  apply exists_congr; intro d
  apply exists_congr; intro b
  apply and_congr_right; intro hd
  exact and_congr ((C.raw x).accept_iff (C.accepted x) hd) Iff.rfl

structure Poly (enc : α ↪ List Bool) (C : Plan α) : Prop where
  shape : Shape.Poly enc (fun x => (C.raw x).shape)
  wires : ComputableInPolyTime (fun x => (C.raw x).wires) enc encEdgeList
  bridges : ComputableInPolyTime (fun x => (C.raw x).bridges) enc encEdgeList
  start : ComputableInPolyTime (fun x => ((C.start x).ring,(C.start x).slot)) enc encPair
  bits : ComputableInPolyTime (fun z : α × ℕ => C.bits z.1 z.2) (encProd enc encNat) encBool

theorem efficient (h : C.Poly enc) : C.program.Poly enc := by
  refine ⟨h.shape.sized,?_,h.start,h.bits⟩
  have hw := compress_poly h.wires h.bridges
  exact Pairs.mate_poly.comp ((hw.comp (ComputableInPolyTime.fst enc encNat)).prod
    (ComputableInPolyTime.snd enc encNat))

def Search (x : α) (w : List Bool) := ∃ r, C.Answer x r ∧ w = encReport r

theorem reduction (h : C.Poly enc) : SearchReducible enc encSMITH C.Search SMITH_odd := by
  have he : C.Search = C.program.Search := by
    funext x w
    simp only [Program.Search,Search,answer_iff]
  rw [he]
  exact Program.reduction (C.efficient h)

end Plan

end SmithOdd.Hub
