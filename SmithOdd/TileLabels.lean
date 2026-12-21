module
public import SmithOdd.TileOpen

/-! Relabel a block, including the instruction read in reverse. -/
@[expose] public section
namespace SmithOdd.Pairing.Schedule
open Network Tape

def relocate (f : ℕ → ℕ) (R : Routes) : Routes :=
  (rename f (base R), rename f (left R), (f (center R).1,f (center R).2),rename f (right R))

variable {f : ℕ → ℕ} {R : Routes} (hf : Function.Injective f) (hz : f 0 = 0)

theorem relocate_route (R : Routes) (s : Bool) :
    route (relocate f R) s = rename f (route R s) := by cases s <;> rfl

include hf hz in
theorem relocate_side (R : Routes) (s : Bool) :
    side (relocate f R) s = rename f (side R s) := by
  rw [side,relocate_route]
  exact rename_fold hf hz _ _

include hf hz in
theorem relocate_link (R : Routes) (s : Bool) :
    link (relocate f R) s = (f (link R s).1,f (link R s).2) := by
  cases s with
  | false => rfl
  | true =>
    change (partner 0 (side (relocate f R) false),_) = _
    have h := rename_partner hf 0 (side R false)
    rw [hz] at h
    rw [relocate_side hf hz,h]; rfl

include hf hz in
theorem Good.relocate_ok (h : Good R) : Good (relocate f R) := by
  have hc := rename_legal hf hz (center R).1 (center R).2 (side R false)
  refine ⟨h.start.rename_of hf hz,fun s => ?_,?_,?_⟩
  · rw [relocate_route]; exact (rename_legalWord hf hz _ _).trans (h.paths s)
  · rw [relocate_side hf hz]; exact hc.trans h.cross
  · rw [relocate_side hf hz,relocate_side hf hz]
    change SameMates (step _ (f (center R).1,f (center R).2)) _
    rw [rename_step hf hz]
    exact h.goal.rename_eq hf

end SmithOdd.Pairing.Schedule

namespace SmithOdd.Pairing.Tile
open Network Tape Schedule

abbrev Signs := Bool × Bool × Bool

/-- Swap the two caps inside each negated operand. -/
def flip (s : Signs) (i : ℕ) :=
  if s.1 ∧ 2 ≤ i ∧ i ≤ 5 then (if i < 4 then i+2 else i-2) else
  if s.2.1 ∧ 8 ≤ i ∧ i ≤ 11 then (if i < 10 then i+2 else i-2) else
  if s.2.2 ∧ 16 ≤ i ∧ i ≤ 19 then (if i < 18 then i+2 else i-2) else i

def offset (a i : ℕ) := if i = 0 then 0 else a+i
def label (a : ℕ) (s : Signs) (i : ℕ) := offset a (flip s i)
def back (a : ℕ) (s : Signs) (x : ℕ) := flip s (x-a)
def put (a : ℕ) (s : Signs) (R : Routes) := relocate (label a s) R

theorem invol (s : Signs) (i : ℕ) : flip s (flip s i) = i := by
  by_cases h : i < 20
  · have ht : ∀ b : Signs, ∀ k : Fin 20, flip b (flip b k) = k.val := by decide +kernel
    exact ht s ⟨i,h⟩
  · have he : flip s i = i := by unfold flip; split_ifs <;> first | rfl | omega
    rw [he,he]

theorem flip_pos (s : Signs) (i : ℕ) : flip s i = 0 ↔ i = 0 := by
  unfold flip; split_ifs <;> grind

theorem flip_lt (s : Signs) (i : ℕ) : flip s i < 24 ↔ i < 24 := by
  unfold flip; split_ifs <;> grind

variable {s : Signs} {a : ℕ}

@[simp] theorem zero (a : ℕ) (s : Signs) : label a s 0 = 0 := by simp [label,offset,flip_pos]

@[simp] theorem back_label (a : ℕ) (s : Signs) (i : ℕ) : back a s (label a s i) = i := by
  unfold back label offset
  rw [show (if flip s i = 0 then 0 else a+flip s i)-a = flip s i by split <;> omega]
  exact invol _ _

theorem inj (a : ℕ) (s : Signs) : Function.Injective (label a s) :=
  Function.LeftInverse.injective (f := label a s) (g := back a s) (back_label a s)

theorem label_back {i : ℕ} (hi : a < i) : label a s (back a s i) = i := by
  unfold label back offset
  rw [invol]; split <;> omega

theorem inside {i : ℕ} : Inside a (a+24) (label a s i) ↔ Inside 0 24 i := by
  have := flip_lt s i
  have := flip_pos s i
  unfold Inside label offset; split <;> omega

theorem good {R : Routes} (h : Good R) : Good (put a s R) :=
  h.relocate_ok (inj a s) (zero a s)


theorem ends_at (a : ℕ) (s : Signs) : label a s 24 = a+24 := by simp [label,offset,flip]

theorem translate (a : ℕ) (s : Signs) (W : Wiring) :
    rename (label a s) W = rename (offset a) (rename (flip s) W) := by
  simp [rename,List.map_map,label,Function.comp_def]

theorem base_perm (a : ℕ) (s : Signs) :
    (rename (label a s) pairs).Perm (rename (offset a) pairs) := by
  rw [translate]
  have hp : (rename (flip s) pairs).Perm pairs := by
    rcases s with ⟨_|_,_|_,_|_⟩ <;> decide +kernel
  exact hp.map _

theorem offset_inj (a : ℕ) : Function.Injective (offset a) := by
  intro x y h; unfold offset at h; split_ifs at h <;> omega

theorem through_iff {U Z : Wiring} (a : ℕ) (s : Signs) :
    through a (a+24) (rename (label a s) Z) (rename (label a s) U) ↔ through 0 24 Z U := by
  constructor
  · intro h f hu hz i hi
    have he (W : Wiring) (hh : Respects W f) :
        Respects (rename (label a s) W) (f ∘ back a s) := by
      rw [rename_respects]; simpa only [Function.comp_def,back_label] using hh
    have hx := h _ (he _ hu) (he _ hz) (label a s i) (inside.mpr hi)
    simpa only [Function.comp_apply,back_label,show back a s 0 = 0 by
        simpa only [zero] using back_label a s 0] using hx
  · intro h f hu hz x hx
    rw [rename_respects] at hu hz
    have ha := label_back (s := s) hx.1
    have hi : Inside 0 24 (back a s x) := inside.mp (ha.symm ▸ hx)
    simpa only [Function.comp_apply,ha,zero] using h _ hu hz _ hi

theorem perm_iff {U V : Wiring} (h : U.Perm V) (f : Color ℕ) :
    Respects U f ↔ Respects V f := by simp only [Respects,h.mem_iff]

theorem through_perm {U V Z : Wiring} (h : U.Perm V) :
    through a (a+24) U Z ↔ through a (a+24) V Z := by
  simp only [through,perm_iff h]

def atData (a : ℕ) (x y z : Bool) :=
  signal (a+1) x ++ signal (a+7) y ++ signal (a+15) z ++ [(a+13,a+14),(a+21,a+22),(a+23,a+24)]

theorem at_eq (a : ℕ) (x y z : Bool) : atData a x y z = rename (offset a) (data x y z) := by
  cases x <;> cases y <;> cases z <;> rfl


theorem signal_flip (s : Signs) (x y z : Bool) :
    (rename (flip s) (signal 1 (x ^^ s.1))).Perm (signal 1 x) ∧
    (rename (flip s) (signal 7 (y ^^ s.2.1))).Perm (signal 7 y) ∧
    (rename (flip s) (signal 15 (z ^^ s.2.2))).Perm (signal 15 z) ∧
    rename (flip s) pad = pad := by
  refine ⟨?_,?_,?_,?_⟩
  · rcases s with ⟨_|_,_|_,_|_⟩ <;> cases x <;> decide +kernel
  · rcases s with ⟨_|_,_|_,_|_⟩ <;> cases y <;> decide +kernel
  · rcases s with ⟨_|_,_|_,_|_⟩ <;> cases z <;> decide +kernel
  · rcases s with ⟨_|_,_|_,_|_⟩ <;> decide +kernel

theorem rename_append (f : ℕ → ℕ) (W U : Wiring) :
    rename f (W ++ U) = rename f W ++ rename f U := List.map_append

theorem data_perm (a : ℕ) (s : Signs) (x y z : Bool) :
    (rename (label a s) (data (x ^^ s.1) (y ^^ s.2.1) (z ^^ s.2.2))).Perm (atData a x y z) := by
  rw [translate,at_eq]
  apply List.Perm.map
  obtain ⟨h1,h2,h3,hp⟩ := signal_flip s x y z
  simp only [data,rename_append,hp]
  exact ((h1.append h2).append h3).append_right _

theorem data_iff (a : ℕ) (s : Signs) (x y z : Bool) (W : Wiring) :
    through a (a+24) (atData a x y z) (rename (label a s) W) ↔
      through 0 24 (data (x ^^ s.1) (y ^^ s.2.1) (z ^^ s.2.2)) W := by
  rw [← through_perm (data_perm a s x y z),through_iff]

structure LocalOK (a : ℕ) (R : Routes) (Z : Wiring) (b v : Bool) : Prop where
  exact : through a (a+24) Z (side R b) ↔ v = true
  safe : through a (a+24) Z (side R b) →
    ∀ k, through a (a+24) Z (stateAt (base R) (route R b) k)

theorem put_ok {R : Routes} {b v x y z : Bool}
    (h : PrefixOK R (data (x ^^ s.1) (y ^^ s.2.1) (z ^^ s.2.2)) b v) :
    LocalOK a (put a s R) (atData a x y z) b v := by
  unfold put
  constructor
  · rw [relocate_side (inj a s) (zero a s),data_iff]; exact h.exact
  · intro he k
    rw [relocate_side (inj a s) (zero a s),data_iff] at he
    rw [relocate_route]
    change through _ _ _ (stateAt (rename (label a s) (base R)) _ _)
    rw [rename_state (inj a s) (zero a s),data_iff]
    exact h.safe he k

theorem rest (a : ℕ) (x y z : Bool) : through a (a+24) (atData a x y z) (rename (offset a) pairs) := by
  let t : Signs := (false,false,false)
  have hp := base_perm a t
  have he := (put_ok (a := a) (s := t) (x := x) (y := y) (z := z)
    (test_ok _ _ _ false))
  have ht := he.safe (he.exact.mpr rfl) 0
  change through _ _ _ (rename (label a t) pairs) at ht
  intro g hu hz
  exact ht g ((perm_iff hp g).mpr hu) hz

end SmithOdd.Pairing.Tile
