module
public import SmithOdd.Tile

/-! The open-read behavior of the fixed blocks, in both directions. -/
@[expose] public section
namespace SmithOdd.Pairing.Tile
open Network Tape Schedule

def open1 (y z : Bool) := signal 7 y ++ signal 15 z ++ pad
def open2 (x z : Bool) := signal 1 x ++ signal 15 z ++ pad
def open3 (x y : Bool) := signal 1 x ++ signal 7 y ++ pad

theorem pairs_eq : pairs = [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),
    (14,15),(16,17),(18,19),(20,21),(22,23)] := rfl

theorem first (y z : Bool) : Dormant 24 1 pairs (open1 y z) := by
  intro g hU hZ
  cases y <;> cases z <;>
    simp [pairs_eq,open1,pad,signal,Respects] at hU hZ ⊢ <;> grind

theorem second (x z : Bool) : Dormant 24 7 pairs (open2 x z) := by
  intro g hU hZ
  cases x <;> cases z <;>
    simp [pairs_eq,open2,pad,signal,Respects] at hU hZ ⊢ <;> grind

theorem last (x y : Bool) : Dormant 24 15 pairs (open3 x y) := by
  intro g hU hZ
  cases x <;> cases y <;>
    simp [pairs_eq,open3,pad,signal,Respects] at hU hZ ⊢ <;> grind

def innerWrite : Wiring := [(0,3),(11,19),(17,10),(18,16),(8,1),(2,9),(4,5),
    (6,7),(12,13),(14,15),(20,21),(22,23)]
def endWrite : Wiring := [(0,4),(11,19),(16,18),(5,3),(10,17),(8,1),(2,9),
    (6,7),(12,13),(14,15),(20,21),(22,23)]

theorem pre_eq : side write false = innerWrite := by decide +kernel
theorem post_eq : side write true = endWrite := by decide +kernel

theorem cross_iff (s : Bool) (g : Color ℕ) (q : Bool) :
    Respects (side write s) (crossed 0 (link write s).1 g q) ↔
      g 4 = g 3 ∧ q = g 5 ∧ g 11 = g 19 ∧ g 17 = g 10 ∧ g 18 = g 16 ∧
      g 8 = g 1 ∧ g 2 = g 9 ∧ g 6 = g 7 ∧ g 12 = g 13 ∧ g 14 = g 15 ∧
      g 20 = g 21 ∧ g 22 = g 23 := by
  cases s
  · rw [pre_eq,show (link write false).1 = 4 from rfl]
    simp [innerWrite,crossed,Respects]; tauto
  · rw [post_eq,show (link write true).1 = 3 by decide +kernel]
    simp [endWrite,crossed,Respects]; grind

def island (x : Bool) (i : ℕ) :=
  if x then [1,3,4,6,7,8].contains i else [3,4].contains i

theorem anchor_forces (s x y : Bool)
    (h : Anchored 0 24 (link write s).1 15 (side write s) (open3 x y)) :
    x = true ∧ y = true := by
  by_contra hn
  have hc : Respects (side write s) (crossed 0 (link write s).1 (island x) false) := by
    rw [cross_iff]
    cases x <;> decide +kernel
  have hz : Respects (open3 x y) (island x) := by
    cases x <;> cases y <;> simp [open3,signal,pad,Respects,island] at hn ⊢
  have he : island x 24 = false := by cases x <;> decide +kernel
  have hf (k : ℕ) (_ : k < 6) : island x (15+k) = false := by
    unfold island; split <;> simp <;> omega
  have ha := h _ hc hz he hf 3 (by decide) (by decide)
  cases x <;> simp [island] at ha

theorem special (s x y : Bool) :
    Special 0 24 (link write s).1 15 (side write s) (open3 x y) := by
  intro h g q hU hZ
  obtain ⟨rfl,rfl⟩ := anchor_forces s x y h
  rw [cross_iff] at hU
  simp [open3,pad,signal,Respects] at hZ ⊢
  grind

end SmithOdd.Pairing.Tile
