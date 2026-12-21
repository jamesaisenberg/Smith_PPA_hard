module
public import SmithOdd.LeafReplace
public import SmithOdd.ChordChild

/-! Number a chorded child locally, then assign its contacts to the
storage word terminals, the delegated pairs and the new ring positions.
The entry is not a free leg. The chord is a direct pair until sealing. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

structure ChordRing where
  r : ℕ
  many : 0 < r
  n : ℕ
  l : ℕ
  parity : ChordParity.Layout n l (l+6)
  body : Pairing.Wiring
  cover : (ends ((r+l,r+(l+6)) :: body)).Perm (positive r ++ (positive n).map (r+·))

namespace ChordRing
variable (C : ChordRing)

def chord := (C.r+C.l,C.r+(C.l+6))
def legs := C.chord :: C.body
def redirect (j i : ℕ) := if i == C.r+j then 0 else i
def cycle (m : ℕ → Bool) : Pairing.Wiring :=
  (List.range C.n).flatMap fun i => if m i then [] else [(C.r+i,C.r+((i+1)%C.n))]

def physical (j : ℕ) (c : Bool) (m : ℕ → Bool) : Pairing.Wiring :=
  C.cycle m ++ (if c then [] else [C.chord]) ++
    (if j == 0 then (0,C.r)::C.body else Tape.rename (C.redirect j) C.body)

theorem cycle_iff (m : ℕ → Bool) (f : Color ℕ) :
    Respects (C.cycle m) f ↔ ∀ i < C.n, m i = false →
      f (C.r+i) = f (C.r+ (if i+1 = C.n then 0 else i+1)) := by
  have he (i : ℕ) (hi : i < C.n) : (i+1)%C.n = if i+1 = C.n then 0 else i+1 := by
    split
    · rename_i h; rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h i hi hm
    rw [← he i hi]
    exact h (C.r+i,C.r+((i+1)%C.n)) (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [hm]⟩)
  · intro h e he'
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp he'
    have hl := List.mem_range.mp hi
    cases hb : m i with
    | true => simp [hb] at hm
    | false =>
      simp only [hb,Bool.false_eq_true,ite_false,List.mem_singleton] at hm
      subst e; simpa only [he i hl] using h i hl hb

def base : ChordRing where
  r := 14
  many := by decide
  n := 58
  l := 19
  parity := ChordChild.layout
  body := ChordChild.wires
  cover := by decide +kernel

theorem base_physical (j c m) : base.physical j c m = ChordChild.physical j c m := rfl

end ChordRing

structure Site (D : Scheme) (C : ChordRing) where
  y : ℕ
  earlier : List ℕ
  shape : Shape
  old : D.children = earlier ++ [y]
  new : shape.children = earlier ++ [y]
  sizes : ∀ i ∈ 0 :: earlier, D.shape.size i = shape.size i
  size : shape.size y = C.n
  K : Pairing.Wiring
  U : Pairing.Wiring
  delegate : (D.bare y).Perm (K ++ U)
  pin : ℕ → ℕ
  entry : pin 0 = shape.board.parent y
  pins : ((positive C.r).map pin).Perm (ends K ++ D.terminalsAt y)

namespace Site
variable {D : Scheme} {C : ChordRing} (A : Site D C)

def label (i : ℕ) := if i < C.r then A.pin i else A.shape.board.pos A.y (i-C.r)

theorem socket {i : ℕ} (hi : i < C.r) : A.label i = A.pin i := ite_eq_left hi

@[simp] theorem loc (k : ℕ) : A.label (C.r+k) = A.shape.board.pos A.y k := by
  simp [label]

theorem contacts : (ends (Tape.rename A.label C.legs)).Perm
    (ends A.K ++ D.terminalsAt A.y ++ A.shape.legs A.y) := by
  rw [Tape.rename_ends]
  refine (C.cover.map A.label).trans ?_
  rw [List.map_append,List.map_map,
    List.map_congr_left (l := positive C.r) (g := A.pin) (fun i hi => A.socket (positive_mem.mp hi).2)]
  simpa [Shape.legs,A.size,Function.comp_def] using
    A.pins.append_right ((positive C.n).map (A.shape.board.pos A.y))

def assembly : Replacement D where
  y := A.y
  earlier := A.earlier
  shape := A.shape
  old := A.old
  new := A.new
  sizes := A.sizes
  K := A.K
  U := A.U
  W := Tape.rename A.label C.legs
  delegate := A.delegate
  contacts := A.contacts

abbrev raw := A.assembly.raw
theorem child : A.y ∈ A.raw.B.children := A.assembly.split.child
theorem len : A.raw.B.size A.y = C.n := A.size

theorem wire : (A.raw.B.pos A.y C.l,A.raw.B.pos A.y (C.l+6)) ∈ A.raw.wires := by
  change _ ∈ Tape.rename A.label (C.chord :: C.body) ++ A.U
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨_,List.mem_cons_self,Prod.ext (A.loc _) (A.loc _)⟩

theorem outside {i : ℕ} (hi : i < C.r) : A.raw.Outside A.y (A.pin i) := by
  by_cases h : i = 0
  · rw [h,A.entry]; exact A.raw.outside_parent A.y A.y (A.raw.B.child A.child) A.child
  have hm := A.pins.mem_iff.mp (List.mem_map.mpr ⟨i,positive_mem.mpr ⟨by omega,hi⟩,rfl⟩)
  apply A.assembly.frame.outside
  rcases List.mem_append.mp hm with hk|ht
  · obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hk
    exact D.remaining_outside A.assembly.child _ (List.mem_flatMap.mpr
      ⟨e,List.mem_append_left _ (A.delegate.mem_iff.mpr (List.mem_append_left _ he)),hx⟩)
  · obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    rw [← he]
    exact D.name_outside A.assembly.child (D.shape.board.child A.assembly.child)
      (positive_mem.mp hu).2

end Site
end SmithOdd.Hub
