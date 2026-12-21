module
public import SmithOdd.ReadPoly

/-! A wire description of the selector exterior, for checking a compiler
by inspecting individual pairs. The pending return has one loose end. -/
@[expose] public section
namespace SmithOdd.Hub.ReadChain
open Network Pairing

structure Diagram where
  pairs : Pairing.Wiring
  last : ℕ
  size : ℕ

namespace Diagram

def initial (a t x : Bool) : Diagram := ⟨SelectorBlock.Return.opened a t x,37,38⟩

def push (R : Diagram) (d : Bool) : Diagram :=
  ⟨R.pairs ++ [(R.last,if d then R.size+5 else R.size),(R.size+1,R.size+2),(R.size+3,R.size+4)],
    if d then R.size else R.size+5,R.size+6⟩

def draw (dirs : List Bool) (a t x : Bool) := dirs.foldl push (initial a t x)

def wires (R : Diagram) := (R.last,0) :: R.pairs

structure Models (R : Diagram) (E : Window) : Prop where
  size : R.size = E.width
  positive : 0 < R.size
  last : R.last ≠ 0
  free : 0 ∉ ends R.pairs
  colors : ∀ v, E.allows v → Respects R.wires v

theorem initial_model (a t x : Bool) : (initial a t x).Models (Window.writer a t x) := by
  refine ⟨rfl,by change 0 < 38; decide,by change (37 : ℕ) ≠ 0; decide,?_,?_⟩
  · cases a <;> cases t <;> cases x <;> decide +kernel
  · intro v h
    have hh := (SelectorBlock.Return.open_iff a t x v).mp h
    exact respects_cons.mpr ⟨hh.2,hh.1⟩

theorem Models.next {R : Diagram} {E : Window} (h : R.Models E) (d : Bool) (r : ℕ) :
    (R.push d).Models (E.add d r) := by
  have hp := h.positive
  have ht := h.last
  refine ⟨congrArg (·+6) h.size,by change 0 < R.size+6; omega,?_,?_,?_⟩
  · simp [push]; split <;> omega
  · simp only [push,ends_append,List.mem_append,not_or]
    refine ⟨h.free,?_⟩
    cases d <;> simp [ends,Ne.symm ht,hp.ne]
  intro v hv
  obtain ⟨hh,ha,hb,hc⟩ := hv
  obtain ⟨hl,ho⟩ := respects_cons.mp (h.colors _ hh)
  rw [wires,push,respects_cons,respects_append]
  refine ⟨?_,?_,?_⟩
  · simpa only [h.size,Window.output] using hc
  · apply Raw.agree_on_ends ho
    intro i hi
    have hn : i ≠ 0 := by rintro rfl; exact h.free hi
    simp [Window.close,hn]
  · have he : v R.last = v (E.input d) := by
      simpa [Window.close,ht] using hl
    simp [h.size,Respects,Window.input] at he ⊢
    exact ⟨he,ha,hb⟩

theorem models (dirs : List Bool) (a t x : Bool) :
    (draw dirs a t x).Models ((build dirs).exterior a t x) := by
  induction dirs using List.reverseRecOn with
  | nil => exact initial_model _ _ _
  | append_singleton L d ih =>
    rw [snoc,draw,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ih.next d (build L).ring.r

end Diagram

def index (i : ℕ) := if i < 14 then SelectorBlock.port i else 38+(i-14)

theorem exterior_port (dirs : List Bool) (a t x : Bool) (i : ℕ) (hi : i < (build dirs).ring.r) :
    ((build dirs).exterior a t x).port i = index i := by
  induction dirs using List.reverseRecOn with
  | nil => exact (ite_eq_left (show i < 14 from hi)).symm
  | append_singleton L d ih =>
    have hr := (layout L).1
    have hw := (layout L).2.2.2.1 a t x
    rw [snoc]
    change (if i < (build L).ring.r then ((build L).exterior a t x).port i
      else ((build L).exterior a t x).width+(i-(build L).ring.r)) = _
    split
    next h => exact ih h
    · rw [index,ite_eq_right (by omega)]
      omega

end SmithOdd.Hub.ReadChain
