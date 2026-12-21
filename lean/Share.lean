import CompactChain
/-! Suppression at the shared interface. In all the lemmas the equalities
on *internal* colors rule out invisible components. -/
namespace SmithOdd.Fast
open Pairing Network ChordCore

def folded (a : Bool) : Wiring :=
  if a then [(7,10),(11,8),(9,13)] else [(7,8),(9,10),(11,13)]

def throughPins : Wiring := [(8,9),(10,11)]

def localOpen (a t x : Bool) :=
  removeAt 0 thirdRow ++ [(0,25)] ++ signal 1 t ++ signal 7 x ++ signal 13 a

theorem exposed_prefix (a t x : Bool) :
    outside a t x = removeAt 0 thirdRow ++ [(0,31)] ++
      signal 1 t ++ signal 7 x ++ signal 13 a ++ signal 25 a := rfl

private theorem empty (f : Color ℕ) : Respects [] f := by simp [Respects]

/-- The unchanged edge 12--13 can be suppressed before using the ring.
The remaining pair incident with 13 leads into the rest of the return. -/
theorem fold_control (a : Bool) (f : Color ℕ) :
    Respects (signal 7 a ++ [(12,13)]) f ↔
      Respects (folded a) f ∧ f 12 = f 13 := by
  cases a <;> simp only [signal,folded,Bool.false_eq_true,↓reduceIte,List.cons_append,
    List.nil_append,respects_cons,empty,and_true] <;> grind

theorem restore_constant (a : Bool) (f : Color ℕ) :
    Respects (folded a ++ throughPins) f ↔ f 7 = f 13 ∧ f 8 = f 7 ∧
      f 9 = f 7 ∧ f 10 = f 7 ∧ f 11 = f 7 := by
  cases a <;> simp only [folded,throughPins,Bool.false_eq_true,↓reduceIte,List.cons_append,
    List.nil_append,respects_cons,empty,and_true] <;> grind

/-- Insert the two passive pairs in arbitrary wires. No assumption that
the original wires join consecutive labels, or that the block is idle. -/
theorem restore_split (f : Color ℕ) (d₂ p₂ d₄ p₄ : ℕ) :
    Respects ([(d₂,8),(9,p₂),(d₄,10),(11,p₄)] ++ throughPins) f ↔
      Respects [(d₂,p₂),(d₄,p₄)] f ∧ f 8 = f d₂ ∧ f 9 = f d₂ ∧
        f 10 = f d₄ ∧ f 11 = f d₄ := by
  simp only [throughPins,List.cons_append,List.nil_append,respects_cons,empty,and_true]
  grind

/-- When X is idle, ignore its two opened program paths. Its first
data signal begins on the return 7, ends at 13, and exposes pins 8..11.
Labels 14..19 here denote the actual six contacts of the X read. -/
def shared (a : Bool) : Wiring :=
  [(7,14),(8,15),(9,16),(10,17),(11,18),(13,19)] ++ signal 14 a

theorem shared_iff (a : Bool) (f : Color ℕ) :
    Respects (shared a) f ↔ Respects (folded a) f ∧
      f 14 = f 7 ∧ f 15 = f 8 ∧ f 16 = f 9 ∧
      f 17 = f 10 ∧ f 18 = f 11 ∧ f 19 = f 13 := by
  cases a <;> simp only [shared,signal,folded,Bool.false_eq_true,↓reduceIte,
    List.cons_append,List.nil_append,respects_cons,empty,and_true] <;> grind

/-- Unexpanded third pairing, with the extra six positions removed.
The shared signal is supplied by the exterior, never by local data. -/
theorem data_only (a t x y : Bool) :
    data a t x y = [(0,25)] ++ signal 1 t ++ signal 7 x ++
      signal 13 a ++ signal 19 y := rfl

end SmithOdd.Fast
#print axioms SmithOdd.Fast.fold_control
#print axioms SmithOdd.Fast.restore_constant
#print axioms SmithOdd.Fast.restore_split
#print axioms SmithOdd.Fast.shared_iff
