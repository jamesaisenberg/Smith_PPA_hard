module
public import SmithOdd.ReadBlank

/-! A static sufficient check for the selector command. Each occurrence
of a different bit either belongs to one of four specified input slots
or has all six contacts identified by the projection. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing ReadChain.Diagram

variable {M : Memory} (P : ReadPlan M)

def Input (p : ℕ) (r : ℕ → ℕ) (A T X i u : ℕ) :=
  (i = T ∧ u = p+1) ∨ (i = X ∧ u = p+7) ∨
  (i = A ∧ (u = p+15 ∨ u = p+29)) ∨ ∀ j < 6, r (u+j) = r u

structure Static (r : ℕ → ℕ) (A T X : ℕ) : Prop where
  route : P.Route r
  fixed : projects r M.fixed (skeleton P.dirs).wires
  reads : ∀ i ∈ M.children, i ≠ P.y → ∀ u ∈ M.occ i, Input P.offset r A T X i u
  root : projects (swap (target M.root.cmds P.k) r)
    (Word.omitPairs (Word.reservedAt P.offset) (M.root.inner P.k)) (skeleton P.dirs).wires

variable {P} {r : ℕ → ℕ} {A T X i u : ℕ}

theorem projects.mono {D E W : Pairing.Wiring} (h : projects r W D) (hs : D ⊆ E) :
    projects r W E := fun e he => (h e he).imp_right (Or.imp (hs ·) (hs ·))

theorem slot (h : P.Route r) {p : ℕ} (hp : 0 < p) (hn : p+5 < 38) (v : Bool) :
    Tape.rename r (signal (P.offset+p) v) = signal p v := by
  have hh (j : ℕ) (hj : j ≤ 5) : r (P.offset+p+j) = p+j := by
    rw [Nat.add_assoc,h.block _ (by omega) (by omega)]
  cases v <;> simp [signal,Tape.rename,h.block p hp (by omega),
    hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),hh 4 (by decide),hh 5 (by decide)]

theorem occurrence (h : P.Route r) (b : Color ℕ) (hu : Input P.offset r A T X i u) :
    projects r (signal u (!b i)) (draw P.dirs (!b A) (!b T) (!b X)).wires := by
  have hl : ∀ p, (i = T ∧ p = 1) ∨ (i = X ∧ p = 7) ∨ (i = A ∧ (p = 15 ∨ p = 29)) →
      projects r (signal (P.offset+p) (!b i)) (draw P.dirs (!b A) (!b T) (!b X)).wires := by
    intro p hp e he
    have hm : (r e.1,r e.2) ∈ Tape.rename r (signal (P.offset+p) (!b i)) :=
      List.mem_map_of_mem he
    rw [slot h (by omega) (by omega)] at hm
    refine .inr (.inl ((test _ _ _ _ _).mpr (.inr ?_)))
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> simp only [ReadChain.Diagram.inputs,List.mem_append] <;> tauto
  rcases hu with ⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl|rfl⟩|hc
  · exact hl _ (.inl ⟨hi,rfl⟩)
  · exact hl _ (.inr (.inl ⟨hi,rfl⟩))
  · exact hl _ (.inr (.inr ⟨hi,.inl rfl⟩))
  · exact hl _ (.inr (.inr ⟨hi,.inr rfl⟩))
  intro e he
  left
  cases hv : b i <;> simp [signal,hv] at he <;> rcases he with rfl|rfl|rfl <;>
    simp [hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),hc 4 (by decide),hc 5 (by decide)]

theorem Static.routed (h : P.Static r A T X) : P.Routed := by
  refine ⟨r,h.route,fun b => ⟨!b A,!b T,!b X,?_⟩⟩
  have hs : (skeleton P.dirs).wires ⊆ (draw P.dirs (!b A) (!b T) (!b X)).wires :=
    fun _ he => (test _ _ _ _ _).mpr (.inl he)
  refine ⟨h.fixed.mono hs,?_,h.root.mono hs⟩
  intro i hi hn e he
  obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
  exact occurrence h.route b (h.reads i hi hn u hu) _ he

end SmithOdd.Hub.ReadPlan
