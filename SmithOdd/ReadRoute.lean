module
public import SmithOdd.ReadDiagram

/-! Map individual contacts of the root matching to the smaller exterior.
It suffices to check each edge separately. The map must cover all exposed
contacts, even when the guard or another block fails. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing
variable {M : Memory} (P : ReadPlan M)

structure Route (r : ℕ → ℕ) : Prop where
  zero : r 0 = 0
  fits : P.offset+37 < M.root.n
  block : ∀ i, 0 < i → i < 38 → r (P.offset+i) = i
  special : M.atIndex P.y (P.order 0) = P.offset+21
  extra : ∀ j < P.dirs.length, ∀ i < 6,
    r (M.atIndex P.y (P.order (j+1))+i) = 38+6*j+i

theorem extra_lt {j i : ℕ} (hj : j < P.dirs.length) (hi : i < 6) :
    M.atIndex P.y (P.order (j+1))+i < M.root.n := by
  have h : P.order (j+1) ∈ List.range (M.occ P.y).length :=
    P.complete.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hj)))
  have hm : M.atIndex P.y (P.order (j+1)) ∈ M.occ P.y := by
    rw [Memory.atIndex,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.mem_range.mp h)]
    exact List.getElem_mem _
  apply List.mem_range.mp
  apply M.coverage.mem_iff.mp
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,P.child,List.mem_flatMap.mpr ⟨_,hm,?_⟩⟩)
  simp [List.mem_range',hi]

namespace Route
variable {P} {r : ℕ → ℕ} (H : P.Route r)
include H

theorem onto (i : ℕ) (hi : i < 38+6*P.dirs.length) :
    ∃ u < M.root.n, r u = i := by
  by_cases hz : i = 0
  · exact ⟨0,M.root.pos,H.zero.trans hz.symm⟩
  by_cases hw : i < 38
  · have := H.fits
    exact ⟨_,show P.offset+i < M.root.n by omega,H.block i (by omega) hw⟩
  have hj : (i-38)/6 < P.dirs.length := by omega
  have hu : (i-38)%6 < 6 := by omega
  exact ⟨_,P.extra_lt hj hu,(H.extra _ hj _ hu).trans (by omega)⟩

theorem first (v : Color ℕ) (i : ℕ) (hi : i < 8) :
    P.pinsAt (v ∘ r) (v 5) i = v (SelectorBlock.port i) := by
  have h : ∀ j : Fin 8, Site.permute j < 8 := by decide +kernel
  rw [pinsAt,ite_eq_left hi]
  have he := M.local_colors P.y (P.order 0) (v ∘ r) (v 5) (h ⟨i,hi⟩)
  change M.colors P.y (v ∘ r) (v 5) (Store.shift _ (Site.permute i)) = _ at he
  rw [he,H.special]
  have hv (u : ℕ) (hu : u < 6) : r (P.offset+21+u) = 21+u := by
    rw [Nat.add_assoc,H.block _ (by omega) (by omega)]
  interval_cases i <;> simp [Memory.eight,Site.permute,SelectorBlock.port,H.zero,
    hv 0 (by decide),hv 1 (by decide),hv 2 (by decide),hv 3 (by decide),
    hv 4 (by decide),hv 5 (by decide)]

theorem pins (v : Color ℕ) (i : ℕ) (hi : i < P.chain.ring.r) :
    P.pinsAt (v ∘ r) (v 5) i = v (ReadChain.index i) := by
  by_cases h : i < 8
  · rw [H.first v i h,ReadChain.index,ite_eq_left (by omega)]
  rw [pinsAt,ite_eq_right h,ReadChain.index]
  by_cases hc : i < 14
  · rw [ite_eq_left hc,ite_eq_left hc,Function.comp_apply,Nat.add_assoc,H.block _ (by omega) (by omega)]
    have he : ∀ j : Fin 14, 8 ≤ j.val → 30+(j.val-8) = SelectorBlock.port j.val := by decide +kernel
    rw [he ⟨i,hc⟩ (by exact Nat.le_of_not_lt h)]
  rw [ite_eq_right hc,ite_eq_right hc]
  have hr : P.chain.ring.r = 14+6*P.dirs.length := (ReadChain.layout _).1
  have hj : (i-14)/6 < P.dirs.length := by omega
  have hu : (i-14)%6 < 6 := by omega
  have he := M.local_colors P.y (P.order ((i-14)/6+1)) (v ∘ r) (v 5)
    (show 2+(i-14)%6 < 8 by omega)
  simp only [Function.comp_apply,Memory.eight,show 2+(i-14)%6 ≠ 0 by omega,
    show 2+(i-14)%6 ≠ 1 by omega,ite_false,Nat.add_sub_cancel_left] at he
  rw [he,H.extra _ hj _ hu,show 38+6*((i-14)/6)+(i-14)%6 = 38+(i-14) by omega]

end Route

def projects (r : ℕ → ℕ) (W E : Pairing.Wiring) :=
  ∀ e ∈ W, r e.1 = r e.2 ∨ (r e.1,r e.2) ∈ E ∨ (r e.2,r e.1) ∈ E

theorem pull {r : ℕ → ℕ} {W E : Pairing.Wiring} {v : Color ℕ}
    (h : projects r W E) (hv : Respects E v) : Respects W (v ∘ r) := by
  intro e he
  rcases h e he with h'|h'|h'
  · exact congrArg v h'
  · exact hv _ h'
  · exact (hv _ h').symm

def swap (u : ℕ) (r : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then r u else if i = u then 5 else r i

theorem swap_color (u : ℕ) (r : ℕ → ℕ) (v : Color ℕ) :
    Tape.crossed 0 u (v ∘ r) (v 5) = v ∘ swap u r := by
  funext i
  simp [Tape.crossed,Function.update_apply,swap]
  split_ifs <;> rfl

structure Check (r : ℕ → ℕ) (b : Color ℕ) (a t x : Bool) : Prop where
  fixed : projects r M.fixed (ReadChain.Diagram.draw P.dirs a t x).wires
  others : ∀ i ∈ M.children, i ≠ P.y →
    projects r (M.supplies i (b i)) (ReadChain.Diagram.draw P.dirs a t x).wires
  root : projects (swap (target M.root.cmds P.k) r)
    (Word.omitPairs (Word.reservedAt P.offset) (M.root.inner P.k))
    (ReadChain.Diagram.draw P.dirs a t x).wires

def Routed := ∃ r, P.Route r ∧ ∀ b, ∃ a t x, P.Check r b a t x

theorem shows (h : P.Routed) : P.Shows := by
  obtain ⟨r,hr,hb⟩ := h
  intro b
  obtain ⟨a,t,x,hc⟩ := hb b
  refine ⟨a,t,x,?_⟩
  intro E v hv
  have hd := (ReadChain.Diagram.models P.dirs a t x).colors v hv
  refine ⟨v ∘ r,v 5,⟨pull hc.fixed hd,fun i hi hn => pull (hc.others i hi hn) hd,?_⟩,?_,?_⟩
  · rw [swap_color]
    exact pull hc.root hd
  · intro i hi
    exact (hr.pins v i hi).trans (congrArg v (ReadChain.exterior_port _ _ _ _ _ hi).symm)
  · intro hu i hi
    obtain ⟨u,hm,he⟩ := hr.onto i (hi.trans_eq ((ReadChain.layout P.dirs).2.2.2.1 a t x))
    exact (congrArg v he.symm).trans (hu.1 u hm)

end SmithOdd.Hub.ReadPlan
