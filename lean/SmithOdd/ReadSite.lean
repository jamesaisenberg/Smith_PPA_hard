module
public import SmithOdd.ReadPins
public import SmithOdd.LeafD6
public import SmithOdd.LeafGlobal

/-! Install the generated selector in a scheduled memory. The new
shape, wire deletion, terminal list and passive behavior are derived
from the marker and the read order. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

structure ReadPlan (M : Memory) where
  y : ℕ
  earlier : List ℕ
  last : M.children = earlier ++ [y]
  offset : ℕ
  dirs : List Bool
  order : ℕ → ℕ
  complete : ReadChain.Order order dirs.length (M.occ y).length
  held : M.root.Reserved (Word.reservedAt offset)

namespace ReadPlan
variable {M : Memory} (P : ReadPlan M)

abbrev chain := ReadChain.build P.dirs

theorem child : P.y ∈ M.children := by simp [P.last]

theorem ne : P.y ≠ 0 := M.scheme.child_ne P.child

def shape : Shape where
  children := M.children
  size i := if i = P.y then P.chain.ring.n else M.scheme.shape.size i
  odd := M.scheme.shape.odd
  bound j hj := by rw [ite_eq_right P.ne.symm]; exact M.scheme.shape.bound j hj
  long i hi := by
    split
    · have := P.chain.ring.parity.inside; omega
    · exact M.scheme.shape.long i hi
  even i hi := by
    split
    · exact P.chain.ring.parity.even
    · exact M.scheme.shape.even i hi
  nodup := M.distinct

theorem sizes (i : ℕ) (hi : i ∈ 0 :: P.earlier) :
    M.scheme.shape.size i = P.shape.size i := by
  have hd := M.distinct
  rw [P.last,List.nodup_append] at hd
  have hn : i ≠ P.y := (List.mem_cons.mp hi).elim (fun h => h ▸ P.ne.symm)
    (fun h => hd.2.2 i h P.y List.mem_cons_self)
  exact (ite_eq_right hn).symm

theorem entry : M.scheme.name P.y 0 = P.shape.board.parent P.y := by
  simp only [Scheme.name,ite_true,Board.parent,ite_eq_right P.ne]
  let row (S : Shape) (j : ℕ) := (List.range (S.size j)).map fun k => (j,k)
  have hx : row M.scheme.shape 0 = row P.shape 0 := by
    unfold row; rw [P.sizes 0 List.mem_cons_self]
  have hi : (0,P.y) ∈ row M.scheme.shape 0 := List.mem_map.mpr
    ⟨P.y,List.mem_range.mpr (M.scheme.shape.bound _ P.child),rfl⟩
  change 2 * (M.scheme.shape.slots.idxOf (0,P.y)+1) = 2 * (P.shape.slots.idxOf (0,P.y)+1)
  have he (S : Shape) : S.slots = row S 0 ++ S.children.flatMap (row S) :=
    List.flatMap_cons
  rw [he,he P.shape,← hx,List.idxOf_append_of_mem hi,List.idxOf_append_of_mem hi]

def cap (i : ℕ) := M.scheme.name 0 (P.offset+30+i)
def K := ReadChain.reserved P.cap

theorem keep (i : ℕ) (hi : i = 0 ∨ i = 2 ∨ i = 4) :
    (P.cap i,P.cap (i+1)) ∈ M.scheme.bare P.y := by
  have he : (P.offset+30+i,P.offset+30+(i+1)) ∈ Word.reservedAt P.offset := by
    rcases hi with rfl|rfl|rfl <;>
      simp [Word.reservedAt,Tape.rename,SelectorBlock.Ownership.reserved,
        SelectorBlock.Interval.shift,Nat.add_assoc]
  have hw := P.held.initially he
  have ha : ∀ c ∈ M.root.first :: M.root.cmds, P.offset+30+i ≠ c.1 ∧
      P.offset+30+(i+1) ≠ c.1 := by
    have h := endpoints (W := Word.reservedAt P.offset) (.inl he)
    intro c hc
    exact ⟨fun e => P.held.avoids c hc (e ▸ h.1),fun e => P.held.avoids c hc (e ▸ h.2)⟩
  apply List.mem_append_right
  have hm : 0 ∈ (0 :: M.scheme.children).erase P.y :=
    (List.mem_erase_of_ne P.ne.symm).mpr List.mem_cons_self
  refine List.mem_flatMap.mpr ⟨0,hm,?_⟩
  change _ ∈ (M.word 0).wires _ _
  rw [M.root_word]
  exact SelectorBlock.Ownership.ring_keeps _ _ (by omega) (by omega) hw M.root.initial.nodup ha

def remaining :=
  (((M.scheme.bare P.y).erase (P.cap 0,P.cap 1)).erase (P.cap 2,P.cap 3)).erase (P.cap 4,P.cap 5)

theorem delegate : (M.scheme.bare P.y).Perm (P.K ++ P.remaining) := by
  have h1 : (P.cap 2,P.cap 3) ≠ (P.cap 0,P.cap 1) := by
    simp [cap,Scheme.name,Scheme.out]
  have h2 : (P.cap 4,P.cap 5) ≠ (P.cap 0,P.cap 1) := by
    simp [cap,Scheme.name,Scheme.out]
  have h3 : (P.cap 4,P.cap 5) ≠ (P.cap 2,P.cap 3) := by
    simp [cap,Scheme.name,Scheme.out]
  have ha := P.keep 0 (by decide)
  have hb := (List.mem_erase_of_ne h1).mpr (P.keep 2 (by decide))
  have hc := (List.mem_erase_of_ne h3).mpr ((List.mem_erase_of_ne h2).mpr (P.keep 4 (by decide)))
  exact (List.perm_cons_erase ha).trans (List.Perm.cons _
    ((List.perm_cons_erase hb).trans (List.Perm.cons _ (List.perm_cons_erase hc))))

def pins := ReadChain.pin (M.scheme.name P.y) P.cap P.order

theorem contact_list :
    ((positive P.chain.ring.r).map P.pins).Perm (ends P.K ++ M.scheme.terminalsAt P.y) := by
  rw [show P.chain.ring.r = _ from (ReadChain.layout P.dirs).1]
  change List.Perm ((positive (14+6*P.dirs.length)).map P.pins) (ends P.K ++ (positive (M.word P.y).n).map (M.scheme.name P.y))
  rw [M.child_word P.child]
  exact ReadChain.pins _ _ _ P.complete

def site : Site M.scheme P.chain.ring where
  y := P.y
  earlier := P.earlier
  shape := P.shape
  old := P.last
  new := P.last
  sizes := P.sizes
  size := ite_eq_left rfl
  K := P.K
  U := P.remaining
  delegate := P.delegate
  pin := P.pins
  entry := P.entry
  pins := P.contact_list

theorem passive : P.site.Matches P.chain.response := by
  intro v f
  change Respects (P.chain.response.target v) (f ∘ P.pins) ↔
    Respects ((M.word P.y).row ((M.word P.y).endIndex v)) (f ∘ M.scheme.name P.y) ∧ Respects P.K f
  rw [M.child_word P.child,Store.endpoint]
  exact ReadChain.matching _ _ _ (dirs := P.dirs) P.complete v f

theorem compatible : P.site.assembly.Compatible := P.site.compatible _ P.passive

def Presents := ∀ b, ∃ a t x, P.site.Presents b (P.chain.exterior a t x)

theorem covered (h : P.Presents) : P.site.Covered := ReadChain.covered P.site h

end ReadPlan
end SmithOdd.Hub
