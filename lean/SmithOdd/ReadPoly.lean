module
public import SmithOdd.ReadTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! From ordinary memory descriptions, a selector index, its offset,
directions and a permutation to the new board in polynomial time. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Tape Pairing Double Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
variable {α β : Type} {enc : α ↪ List Bool} {src : β ↪ List Bool}
  {M : α → Memory} {P : ∀ x, ReadPlan (M x)}

structure Poly (enc : α ↪ List Bool) {M : α → Memory} (P : ∀ x, ReadPlan (M x)) : Prop where
  memory : Memory.Poly enc M
  index : ComputableInPolyTime (fun x => (P x).y) enc encNat
  offset : ComputableInPolyTime (fun x => (P x).offset) enc encNat
  dirs : ComputableInPolyTime (fun x => (P x).dirs) enc (encList encBool)
  order : Names enc (fun x => (P x).order)

private theorem erase_poly {L : α → List β} {a : α → β} [BEq β] [LawfulBEq β]
    (hl : ComputableInPolyTime L enc (encList src)) (ha : ComputableInPolyTime a enc src)
    (hd : ∀ x, (L x).Nodup) :
    ComputableInPolyTime (fun x => (L x).erase (a x)) enc (encList src) := by
  simp_rw [fun x => (hd x).erase_eq_filter (a x)]
  apply filterWithInput hl
  exact (ComputableInPolyTime.snd enc src).bne (ha.comp (.fst enc src))

private theorem nodup_pairs {W : Pairing.Wiring} (h : (ends W).Nodup) : W.Nodup := by
  induction W with
  | nil => exact .nil
  | cons e W ih =>
    change (e.1 :: e.2 :: ends W).Nodup at h
    refine List.nodup_cons.mpr ⟨?_,ih h.tail.tail⟩
    intro he
    exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨e,he,by simp⟩))

theorem bare_nd {N : Memory} (A : ReadPlan N) : (N.scheme.bare A.y).Nodup := by
  have hp := A.site.assembly.before.trans (A.delegate.symm.append_left (N.scheme.piece A.y))
  have hn := hp.nodup_iff.mp (nodup_pairs N.scheme.reference.layout.distinct)
  exact (List.nodup_append.mp hn).2.1

namespace Poly
variable (h : Poly enc P)
include h

theorem size : ComputableInPolyTime (fun x => (P x).chain.ring.n) enc encUnary := by
  have he (x : α) : (P x).chain.ring.n = 58+24*(P x).dirs.length :=
    (ReadChain.layout _).2.1
  simp_rw [he]
  exact (ComputableInPolyTime.const 58).unary_add' (ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const 24).prod ((length_list encBool).comp h.dirs)))

theorem shape : Shape.Poly enc (fun x => (P x).shape) := by
  have hx := ComputableInPolyTime.fst enc encNat
  exact ⟨h.memory.children,ite_decide ((ComputableInPolyTime.snd enc encNat).decide_eq'
    (h.index.comp hx)) (h.size.comp hx) h.memory.words.size⟩

theorem caps : Names enc (fun x => (P x).cap) := by
  have hx := ComputableInPolyTime.fst enc encNat
  have hi := ComputableInPolyTime.snd enc encNat
  exact lookup h.memory.scheme.name (hx.prod (.const 0))
    (((h.offset.comp hx).binary_add' (.const 30)).binary_add' hi)

theorem bare : ComputableInPolyTime (fun x => (M x).scheme.bare (P x).y) enc encEdgeList := by
  have hd (x : α) : (0 :: (M x).scheme.children).Nodup :=
    List.nodup_cons.mpr ⟨fun hi => (M x).scheme.child_ne hi rfl,(M x).distinct⟩
  have hs := h.memory.scheme
  exact hs.build.fixed.listAppend' (flatMapWithInput (erase_poly hs.shape.sized.rings h.index hd)
    (hs.words.wires hs.loc hs.name))

theorem remaining : ComputableInPolyTime (fun x => (P x).remaining) enc encEdgeList := by
  have hc (j : ℕ) := lookup h.caps .id' (.const j)
  have h1 := erase_poly h.bare ((hc 0).prod (hc 1)) (fun x => (P x).bare_nd)
  have h2 := erase_poly h1 ((hc 2).prod (hc 3)) (fun x => (P x).bare_nd.erase _)
  exact erase_poly h2 ((hc 4).prod (hc 5)) (fun x => ((P x).bare_nd.erase _).erase _)

theorem pins : Names enc (fun x => (P x).pins) := by
  have hx := ComputableInPolyTime.fst enc encNat
  have hi := ComputableInPolyTime.snd enc encNat
  have hy := hx.prod (h.index.comp hx)
  have hd := hi.binary_sub' (.const 14)
  have ha : ComputableInPolyTime (fun z : α × ℕ => Site.permute z.2) (encProd enc encNat) encNat := by
    simp only [Site.permute,← List.getD_eq_getElem?_getD]
    exact getBinary (.const _) hi 0
  have first := Store.shift_poly (lookup h.order hx (.const 0))
  have tail := Store.shift_poly (lookup h.order hx ((hd.binary_div' (.const 6)).binary_add' (.const 1)))
  exact ite_decide (hi.binary_lt' (.const 8))
    (lookup h.memory.scheme.name hy (first.comp (ComputableInPolyTime.id'.prod ha)))
    (ite_decide (hi.binary_lt' (.const 14))
      (lookup h.caps hx (hi.binary_sub' (.const 8)))
      (lookup h.memory.scheme.name hy (tail.comp (ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.const 2).binary_add' (hd.binary_mod' (.const 6)))))))

theorem wires : ComputableInPolyTime (fun x => (P x).site.raw.wires) enc encEdgeList := by
  have he (x : α) : (P x).site.raw.wires =
      ReadChain.emit (P x).pins ((P x).shape.board.pos (P x).y) (P x).dirs.length (P x).dirs ++
        (P x).remaining :=
    congrArg (· ++ (P x).remaining) (ReadChain.legs (P x).site)
  simp_rw [he]
  have hx := ComputableInPolyTime.fst enc encNat
  have hs : Names enc (fun x => (P x).shape.board.pos (P x).y) :=
    h.shape.sized.pos hx (h.index.comp hx) (.snd enc encNat)
  exact (ReadChain.emit_poly h.pins hs h.dirs).listAppend' h.remaining

theorem bridges : ComputableInPolyTime (fun x => (P x).site.raw.bridges) enc encEdgeList :=
  h.memory.scheme.bridges

omit h in
theorem tip : ComputableInPolyTime (fun x => (P x).chain.ring.l) enc encNat := by
  have he (x : α) : (P x).chain.ring.l = 19 := (ReadChain.layout _).2.2.1
  simp_rw [he]
  exact .const _

end Poly
end SmithOdd.Hub.ReadPlan
