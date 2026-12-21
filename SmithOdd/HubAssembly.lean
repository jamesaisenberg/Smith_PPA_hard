module
public import SmithOdd.HubWordExit
public import SmithOdd.Raw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Assemble several matching words on a shared board. Counting contacts
can be done on their terminal and slot lists before emission. The wire
generator computes only the first matching step of each program. -/
@[expose] public section

namespace SmithOdd.Hub

open Pairing Network Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- One program of at least two instructions on a finite set of contacts. -/
structure Word where
  n : ℕ
  W : Pairing.Wiring
  first : Wire
  cmds : Pairing.Wiring
  last : Wire
  initial : Matches n W
  legal : legalWord W (first :: (cmds ++ [last])) = true
  final : last.1 = partner 0 W

namespace Word
variable (w : Word)

def size := ringSize w.cmds

def wires (loc name : ℕ → ℕ) := ringBody w.W w.first w.cmds loc name

def contacts (loc name : ℕ → ℕ) :=
  (List.range w.n).tail.map name ++ (List.range w.size).tail.map loc

def Colors (f g : Color ℕ) :=
  Closed 0 (partner 0 w.W) (target w.cmds) (stateAt (step w.W w.first) w.cmds)
    w.cmds.length f g

theorem ends_perm (loc name : ℕ → ℕ) : (ends (w.wires loc name)).Perm (w.contacts loc name) :=
  body_contacts w.initial w.legal w.final loc name

theorem wire_iff (loc name : ℕ → ℕ) (f : Color ℕ) :
    f (loc 0) = f (name 0) ∧ Respects (w.wires loc name) f ↔
      w.Colors (f ∘ name) (f ∘ loc) :=
  body_colors _ _ _ _ _ _

theorem pos : 0 < w.n :=
  Nat.zero_lt_of_lt (target_bound w.initial (program w.initial w.legal w.final).first)

theorem long : 6 ≤ w.size := by unfold size ringSize; omega

theorem even : w.size % 2 = 0 := by unfold size ringSize; omega

def row (k : ℕ) := displayed w.W w.first w.cmds w.last k

theorem row_matches (k : ℕ) : Matches w.n (w.row k) := displayed_matches w.initial w.legal k

theorem realizes (k : ℕ) (hk : k ≤ w.cmds.length+3) (f : Color ℕ) :
    Respects (w.row k) f ↔ ∃ g, w.Colors f g ∧ Phase w.cmds.length k g :=
  ((program w.initial w.legal w.final).realizes_row hk).1

theorem test {E : Pairing.Wiring} (he : Matches w.n E) {k : ℕ} (hk : k ≤ w.cmds.length+2) :
    Test w.n w.W w.first w.cmds E (Ring.exitRow w.size (2*k+1)) ↔
      ¬ (Passes w.n (w.row k) E ↔ Passes w.n (w.row (k+1)) E) :=
  test_exit w.initial w.legal w.final he hk

end Word

/-- Values of word, loc and name matter only on the declared slots or
terminals. A label replaced by a junction may have a different exterior
wire label than its physical slot. -/
structure Collection where
  S : Shape
  word : ℕ → Word
  loc : ℕ → ℕ → ℕ
  name : ℕ → ℕ → ℕ
  fixed : Pairing.Wiring
  bridges : Pairing.Wiring
  lengths : ∀ i ∈ S.board.rings, (word i).size = S.size i
  entry : ∀ i ∈ S.board.rings, loc i 0 = S.board.pos i 0
  pivot : ∀ i ∈ S.board.rings, name i 0 = S.board.parent i

namespace Collection

variable (C : Collection)

def emitted := C.fixed ++ C.S.board.rings.flatMap
  (fun i => (C.word i).wires (C.loc i) (C.name i))

def contacts := ends C.fixed ++ C.S.board.rings.flatMap
  (fun i => (C.word i).contacts (C.loc i) (C.name i))

theorem endpoint_perm : (ends C.emitted).Perm C.contacts := by
  unfold emitted contacts
  rw [ends_append]
  apply List.Perm.append_left
  induction C.S.board.rings with
  | nil => exact List.Perm.nil
  | cons i t ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ends_append]
    exact ((C.word i).ends_perm _ _).append ih

structure WellPlaced : Prop where
  cover : C.contacts.Perm (ends C.bridges ++ C.S.board.free)
  nodup : (ends C.bridges).Nodup
  fresh : ∀ i ∈ ends C.bridges, i ∉ C.S.board.core.vertices

def raw (h : C.WellPlaced) : Raw where
  shape := C.S
  wires := C.emitted
  bridges := C.bridges
  fresh := h.fresh
  layout := by
    have hp := C.endpoint_perm.trans h.cover
    exact ⟨hp.nodup_iff.mpr (List.nodup_append.mpr
      ⟨h.nodup,C.S.free_nd,fun x hx _ hy he => h.fresh _ hx (he.symm ▸ C.S.board.free_core hy)⟩),hp⟩

theorem respects_iff (f : Color ℕ) :
    Respects (C.emitted ++ C.bridges) f ∧
        (∀ i ∈ C.S.board.rings, f (C.S.board.parent i) = f (C.S.board.pos i 0)) ↔
    Respects (C.fixed ++ C.bridges) f ∧
        ∀ i ∈ C.S.board.rings, (C.word i).Colors (f ∘ C.name i) (f ∘ C.loc i) := by
  simp only [emitted,respects_append]
  constructor
  · rintro ⟨⟨⟨hf,ht⟩,hb⟩,hv⟩
    refine ⟨⟨hf,hb⟩,fun i hi => ((C.word i).wire_iff _ _ _).mp ⟨?_,?_⟩⟩
    · rw [C.entry _ hi,C.pivot _ hi]; exact (hv _ hi).symm
    · exact fun e he => ht e (List.mem_flatMap.mpr ⟨i,hi,he⟩)
  · rintro ⟨⟨hf,hb⟩,hw⟩
    have hp (i : ℕ) (hi : i ∈ C.S.board.rings) := ((C.word i).wire_iff _ _ f).mpr (hw i hi)
    refine ⟨⟨⟨hf,?_⟩,hb⟩,?_⟩
    · intro e he
      obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp he
      exact (hp _ hi).2 _ hm
    · intro i hi
      rw [← C.pivot _ hi,← C.entry _ hi]
      exact (hp _ hi).1.symm

def Accept (d : Move) (b : ℕ → Bool) :=
  ∀ f, Respects (C.fixed ++ C.bridges) f →
    (∀ i ∈ C.S.board.rings, (C.word i).Colors (f ∘ C.name i) (f ∘ C.loc i)) →
    (∀ i ∈ C.S.board.rings, Ring.Uniform (C.word i).size (C.S.board.pos i)
      (Mode.rowAt (C.word i).size (d.atRing i) (b i)) f) →
    Within (C.S.board.core.vertices ++ ends C.bridges) f (f 0)

theorem accept_iff (h : C.WellPlaced) (d : Move) (b : ℕ → Bool) :
    (C.raw h).Accept d b ↔ C.Accept d b := by
  have hm (x : ℕ) :
      x ∈ C.S.board.core.vertices ++ ends (C.emitted ++ C.bridges) ↔
        x ∈ C.S.board.core.vertices ++ ends C.bridges := by
    simp only [List.mem_append,ends_append,(C.endpoint_perm.trans h.cover).mem_iff,List.mem_append]
    have hf := @C.S.board.free_core x
    tauto
  constructor
  · intro ha f hf hw hr
    obtain ⟨he,hv⟩ := (C.respects_iff f).mpr ⟨hf,hw⟩
    apply fun x hx => ha f ⟨?_,hv⟩ he x ((hm _).mpr hx)
    intro i hi
    have hri := hr i hi
    rw [C.lengths _ hi] at hri
    exact hri
  · intro ha f hr he x hx
    obtain ⟨hf,hw⟩ := (C.respects_iff f).mp ⟨he,hr.links⟩
    refine ha f hf hw ?_ x ((hm _).mp hx)
    intro i hi
    rw [C.lengths _ hi]
    exact hr.ring _ hi

end Collection
end SmithOdd.Hub
