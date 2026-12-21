module
public import SmithOdd.ScriptPoly

/-! A list of two-input AND equations with signed literal operands.
The interval after the input stores the gate values in evaluation order. -/
@[expose] public section
namespace SmithOdd.Pairing.Net
open Block Schedule Cslib.Complexity Turing.MultiTapeTM

abbrev Gate := ℕ × Lit × Lit
abbrev Data := List Gate × List Lit
abbrev encGate := encProd encNat (encProd encLit encLit)
abbrev encGates := encList encGate
abbrev encLits := encList encLit
abbrev encData := encProd encGates encLits

def window (o k : ℕ) := List.range' (o+1) k
def bits (v : Setting) (o k : ℕ) := (window o k).map v
def names (G : List Gate) := G.map Prod.fst
def Inputs (B : ℕ → Prop) (g : Gate) := B g.2.1.1 ∧ B g.2.2.1
def Ordered (B : ℕ → Prop) (G : List Gate) :=
  ∀ P g R, G = P ++ g :: R → Inputs (fun x => B x ∨ x ∈ names P) g
def Holds (v : Setting) (G : List Gate) :=
  ∀ g ∈ G, v g.1 = (read v g.2.1 && read v g.2.2)

@[simp] theorem length_window (o k : ℕ) : (window o k).length = k := by simp [window]
@[simp] theorem length_bits (v : Setting) (o k : ℕ) : (bits v o k).length = k := by simp [bits]
theorem window_mem {o k x : ℕ} : x ∈ window o k ↔ o < x ∧ x ≤ o+k := by
  simp [window]; omega

structure Realizes (n k : ℕ) (F : List Bool → List Bool) (D : ℕ → Data)
    (extend : List Bool → List Bool) : Prop where
  length : ∀ u, u.length = n → (extend u).length = k
  targets : ∀ o, names (D o).1 = window (o+n) k
  ordered : ∀ o, Ordered (fun x => x ∈ 0 :: window o n) (D o).1
  bounded : ∀ o, ∀ l ∈ (D o).2, l.1 ∈ 0 :: window o (n+k)
  exact : ∀ o (v : Setting), v 0 = false →
    (Holds v (D o).1 ↔ bits v (o+n) k = extend (bits v o n))
  output : ∀ o (v : Setting), v 0 = false → Holds v (D o).1 →
    (D o).2.map (read v) = F (bits v o n)

structure Uniform {α : Type} (enc : α ↪ List Bool) (n : α → ℕ)
    (F : α × List Bool → List Bool) where
  k : α → ℕ
  D : α → ℕ → Data
  extend : α → List Bool → List Bool
  costK : ComputableInPolyTime k enc encUnary
  costD : ComputableInPolyTime (fun p : α × ℕ => D p.1 p.2) (encProd enc encNat) encData
  costE : ComputableInPolyTime (fun p : α × List Bool => extend p.1 p.2) (encProd enc encBits) encBits
  realizes : ∀ a, Realizes (n a) (k a) (fun u => F (a,u)) (D a) (extend a)

end SmithOdd.Pairing.Net
