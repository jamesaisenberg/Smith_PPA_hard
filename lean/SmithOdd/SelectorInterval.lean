module
public import SmithOdd.SelectorSchedule
public import SmithOdd.HubNavigation

/-! Placing a closed matching test in an arbitrary interval of the root
line. The command pivot and the data pivot become opposite ends.
Endpoint parity relates the two coloring tests. -/
@[expose] public section
namespace SmithOdd.SelectorBlock
open Network Pairing Pairing.Schedule Tape

namespace Interval

variable {p m n : ℕ} {w d : Wiring}

def shift (p i : ℕ) := if i = 0 then 0 else p+i
def far (p m i : ℕ) := if i = 0 then p+m else p+i

theorem inj (p : ℕ) : Function.Injective (shift p) := by
  intro x y h; unfold shift at h; split_ifs at h <;> omega

theorem span (hw : Matches m w) (hm : 0 < m) (p x : ℕ) :
    x ∈ ends (rename (shift p) w) ↔ x = 0 ∨ Inside p (p+m) x := by
  rw [rename_ends,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hx := hw.mem.mp hi
    unfold Inside shift
    split <;> omega
  · rintro (rfl|⟨hx,hy⟩)
    · exact ⟨0,hw.mem.mpr hm,rfl⟩
    · exact ⟨x-p,hw.mem.mpr (by omega),by unfold shift; split <;> omega⟩

theorem region (hw : Matches m w) (hm : 0 < m) (hp : 1 < p) (hn : p+m < n) :
    Region n p (p+m) (rename (shift p) w) := by
  have h := span hw hm p
  refine ⟨⟨by rw [rename_ends]; exact hw.nodup.map (inj p),(h _).mpr (.inl rfl)⟩,
    hp,by omega,hn,by omega,?_,?_,?_,h⟩ <;> rw [h] <;> unfold Inside <;> omega

theorem data_ends (hd : Matches m d) (hm : 0 < m) (p : ℕ) :
    (ends (rename (far p m) d)).Perm ((p+m) :: labels p (p+m)) := by
  rw [rename_ends]
  have hn : ((ends d).map (far p m)).Nodup := by
    apply List.Nodup.map_on _ hd.nodup
    intro i hi j hj he
    have h₁ := hd.mem.mp hi
    have h₂ := hd.mem.mp hj
    unfold far at he
    split_ifs at he <;> omega
  have hn' : ((p+m) :: labels p (p+m)).Nodup :=
    List.nodup_cons.mpr ⟨by simp [Inside],List.nodup_range.filter _⟩
  apply (List.perm_ext_iff_of_nodup hn hn').mpr
  intro x
  rw [List.mem_map,List.mem_cons,mem_labels]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hx := hd.mem.mp hi
    unfold Inside far
    split <;> omega
  · rintro (rfl|⟨hx,hy⟩)
    · exact ⟨0,hd.mem.mpr hm,rfl⟩
    · exact ⟨x-p,hd.mem.mpr (by omega),by unfold far; split <;> omega⟩

theorem through_iff (hw : Matches m w) (hd : Matches m d) (hm : 0 < m) (hp : 1 < p) :
    through p (p+m) (rename (far p m) d) (rename (shift p) w) ↔ Passes m w d := by
  constructor
  · intro h f h1 h2 i hi
    let g : Color ℕ := fun x => if x = p+m then f 0 else f (x-p)
    have hw' : Respects (rename (shift p) w) g := by
      rw [rename_respects]
      apply (respects_congr _).mpr h1
      intro j hj
      have := hw.mem.mp hj
      simp only [Function.comp_apply,g,shift]
      split_ifs <;> congr 1 <;> omega
    have hd' : Respects (rename (far p m) d) g := by
      rw [rename_respects]
      apply (respects_congr _).mpr h2
      intro j hj
      have := hd.mem.mp hj
      simp only [Function.comp_apply,g,far]
      split_ifs <;> congr 1 <;> omega
    by_cases hz : i = 0
    · rw [hz]
    · have he := h g hw' hd' (p+i) ⟨by omega,by omega⟩
      simpa [g,show i ≠ m by omega,show 0 ≠ p+m by omega] using he
  · intro h f h1 h2 x hx
    have he := endpoints_eq (region hw hm hp (Nat.lt_succ_self _)) (data_ends hd hm p) h1 h2
    rw [rename_respects] at h1 h2
    have h3 : Respects d (f ∘ shift p) := by
      apply (respects_congr _).mpr h2
      intro i _
      by_cases hi : i = 0 <;> simp [shift,far,hi,he]
    obtain ⟨hx₁,hx₂⟩ := hx
    have ht := h _ h1 h3 (x-p) (by omega)
    simpa [shift,show x-p ≠ 0 by omega,Nat.add_sub_of_le hx₁.le] using ht


def relocate (p : ℕ) (r : Routes) : Routes :=
  (rename (shift p) (base r),rename (shift p) (Schedule.left r),
    (shift p (center r).1,shift p (center r).2),rename (shift p) (Schedule.right r))

theorem path (p : ℕ) (r : Routes) (b : Bool) :
    route (relocate p r) b = rename (shift p) (route r b) := by cases b <;> rfl

theorem position (p : ℕ) (r : Routes) (b : Bool) :
    side (relocate p r) b = rename (shift p) (side r b) := by
  rw [side,path]
  exact rename_fold (inj p) rfl _ _

theorem good_at {r : Routes} (h : Good r) (p : ℕ) : Good (relocate p r) := by
  refine ⟨h.start.rename_of (inj p) rfl,?_,?_,?_⟩
  · intro b
    rw [path]
    exact (rename_legalWord (inj p) rfl _ _).trans (h.paths b)
  · rw [position]
    exact (rename_legal (inj p) rfl _ _ _).trans h.cross
  · rw [position,position]
    change SameMates (step _ (shift p (center r).1,shift p (center r).2)) _
    rw [rename_step (inj p) rfl]
    exact h.goal.rename_eq (inj p)

def testAt (p : ℕ) (a t x y : Bool) := through p (p+38) (rename (far p 38) (data a t x y))

theorem passes (hp : 1 < p) (hw : Matches 38 w) (a t x y : Bool) :
    testAt p a t x y (rename (shift p) w) ↔ judge a t x y w :=
  through_iff hw (matching_sound (centers a t x y).1) (by decide) hp

theorem initial_matches : Matches 38 start := matching_sound (by decide +kernel)

theorem side_test (hp : 1 < p) (a t x y b : Bool) :
    testAt p a t x y (side (relocate p routes) b) ↔ judge a t x y (side routes b) := by
  rw [position]
  exact passes hp (run_matches initial_matches (good.paths b)) a t x y

theorem placed_sound (hp : 1 < p) (a t x y : Bool) :
    Sound (fun _ => True) (fun _ => relocate p routes) (fun _ => testAt p a t x y) := by
  have h := sound a t x y
  constructor
  · intro _ _ U V hu hv he
    unfold testAt through
    apply forall_congr'; intro f
    rw [he.color_iff hu hv]
  · intro _ _
    exact (passes hp initial_matches a t x y).mpr (h.rest 0 trivial)
  · intro _ _ b hb k
    have hs := h.preserve 0 trivial b ((side_test hp a t x y b).mp hb) k
    rw [path]
    change testAt p a t x y (stateAt (rename (shift p) start) _ k)
    rw [rename_state (inj p) rfl]
    exact (passes hp (run_matches initial_matches (legal_take (good.paths b) k)) a t x y).mpr hs


/-- The guard and two boundary lists can contain arbitrarily many blocks.
The event's main block uses the concrete instructions of SelectorBlock.
The outside predicate P may fail. The target bit y drops out of the result. -/
theorem line_changes {B : Address} {D : ℕ → Prop} {Z : Bank} {W : Wiring}
    {T : Table} {q : Event} {P : Prop} {a t x y : Bool}
    (hl : Line n D B Z) (hc : Coherent D T q)
    (hw : Ready n D B (holds T (Schedule.old q)) W)
    (hs : Sound (fun i => D i ∧ i ≠ main q) T (Schedule.judge B Z))
    (addr : B (main q) = (p,p+38))
    (ht : T (main q) = relocate p routes)
    (hd : Z (main q) = rename (far p 38) (data a t x y))
    (hr : rev q = false)
    (hg : listPass (Schedule.judge B Z) T (guards q) ↔ P ∧ (a || !x) = true)
    (h₁ : listPass (Schedule.judge B Z) T (Schedule.old q) ↔ P ∧ old a y = true)
    (h₂ : listPass (Schedule.judge B Z) T (Schedule.new q) ↔
      P ∧ ((a || !x) && new a t x y) = true) (k : ℕ) :
    Changes (acceptsLine n D Z) W (compile W (batch B (event T q))) k ↔
      k = (batch B (prefixJobs T q)).length+2 ∧ P ∧ t = true ∧ x = false := by
  have hp : 1 < p := by
    have h := (hl.span _ hc.atMain).1
    rw [addr] at h
    exact h
  have hf : Schedule.judge B Z (main q) = testAt p a t x y := by
    rw [Schedule.judge,addr,hd]; rfl
  have hb : Boundary T (Schedule.judge B Z) q P a t x y := by
    refine ⟨?_,?_,hr,hg,h₁,h₂⟩
    · rw [hf,ht,side_test hp]
      exact (outcomes a t x y).1
    · rw [hf,ht,side_test hp]
      exact (outcomes a t x y).2.1
  exact hb.changes (extend ht hf (placed_sound hp a t x y) hs) hc hl.realizes hw k

end Interval
end SmithOdd.SelectorBlock
