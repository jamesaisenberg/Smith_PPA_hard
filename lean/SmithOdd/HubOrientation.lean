module
public import SmithOdd.HubNavigation
public import SmithOdd.Response

/-! Local obligations at an open read. U is the internal matching
before the crossed step. Z is the data with one signal missing. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Tape

def Anchored (a e u x : ℕ) (U Z : Wiring) : Prop :=
  ∀ g : Color ℕ, Respects U (crossed 0 u g false) → Respects Z g →
    g e = false → (∀ k < 6, g (x+k) = false) → ∀ z, a < z → z < e → g z = false

def Special (a e u x : ℕ) (U Z : Wiring) : Prop :=
  Anchored a e u x U Z →
  ∀ (g : Color ℕ) (q : Bool), Respects U (crossed 0 u g q) → Respects Z g →
    g e = g (x+5) ∧ q = g x ∧ g (x+1) = g (x+3) ∧ g (x+2) = g (x+4)

def Dormant (e x : ℕ) (U Z : Wiring) : Prop :=
  ∀ g : Color ℕ, Respects U g → Respects Z g →
    g 0 = g x ∧ g e = g (x+5) ∧ g (x+1) = g (x+2) ∧ g (x+3) = g (x+4)

end SmithOdd.Pairing.Schedule
