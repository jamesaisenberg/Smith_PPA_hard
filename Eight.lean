module
public import SmithOdd.ReadChain

/-! One more read using eight cycle vertices. Indices 0–7 are physical
vertices in cycle order, 8–13 are the new contacts and 14 denotes the
old entry. The old wiring stays intact. -/
@[expose] public section
namespace SmithOdd.Hub.Eight
open Network Pairing

def wires : Pairing.Wiring := [(0,7),(1,12),(2,13),(3,10),(4,11),(5,8),(6,9)]

def pick (b : Bool) (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 7 then (if b then 14 else 12)
  else [0,12,13,10,11,8,9][i]?.getD 12

theorem bound : ∀ b (i : Fin 8), 8 ≤ pick b i ∧ pick b i ≤ 14 := by decide +kernel

theorem cover : (ends wires).Perm (List.range 14) := by decide +kernel

theorem small {i : ℕ} (hi : i ∈ ends wires) : i < 14 :=
  List.mem_range.mp (cover.mem_iff.mp hi)

def sectionOK (m : ℕ → Bool) (g : Color ℕ) :=
  ∀ i < 7, m i = false → g i = g (i+1)

def internal (b : Bool) (g : Color ℕ) (last : Bool) :=
  sectionOK (Ring.alt b) g ∧ (b = true → last = g 0 ∧ g 7 = g 14)

private theorem nil (g : Color ℕ) : Respects [] g := by simp [Respects]

theorem passive (b : Bool) (g : Color ℕ) (last : Bool) :
    Respects wires g ∧ internal b g last ↔
      (b = true → last = g 14) ∧ Respects (signal 8 (!b)) g ∧
      ∀ i < 8, g i = g (pick b i) := by
  cases b <;>
    simp [wires,internal,sectionOK,Nat.forall_lt_succ_right,signal,respects_cons,nil,
      pick,Ring.alt] <;> grind

def paint (k i : ℕ) := ([8327, 14495, 16127, 9932][k/2]?.getD (0 : ℕ)).testBit i
def redirect (k : ℕ) (g : Color ℕ) (i : ℕ) := if i = k then false else g i

def certificate (k : ℕ) : Bool :=
  let g := paint k
  let h := redirect k g
  (wires.all fun e => h e.1 == h e.2) &&
    ((List.range 7).all fun i => Ring.forced k i || g i == g (i+1)) &&
    g 7 && g 13 && (!g 8) && (g 9 == g 10) && (g 11 == g 12)

theorem verified : ∀ k : Fin 8, k.val % 2 = 1 → certificate k = true := by decide +kernel

theorem active {k : ℕ} (hl : k < 8) (ho : k%2 = 1) :
    let g := paint k
    Respects wires (redirect k g) ∧ sectionOK (Ring.forced k) g ∧ g 7 = true ∧
    g 13 = true ∧ g 8 = false ∧ g 9 = g 10 ∧ g 11 = g 12 := by
  have hc := verified ⟨k,hl⟩ ho
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hw,hs⟩,he⟩,h1⟩,h2⟩,h3⟩,h4⟩ := hc
  exact ⟨hw,fun j hj hm => (hs j hj).resolve_left (by simp [hm]),he,h1,h2,h3,h4⟩

end SmithOdd.Hub.Eight
