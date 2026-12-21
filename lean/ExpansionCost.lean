import Unspliced

/-! Time bounds for opening the path, adding all chords, assigning port
vertices, suppressing junctions and expanding through the hub. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Network Pairing Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {F : α → Frame}

theorem port_cost : ComputableInPolyTime port encNat encNat :=
  ((ComputableInPolyTime.const 2).binary_mul' .id').binary_add' (.const 3)

theorem decode_cost : ComputableInPolyTime decode encNat encNat :=
  (binary_sub' .id' (.const 3)).binary_div' (.const 2)

theorem last_cost (h : Sized enc (fun a => (F a).B)) :
    ComputableInPolyTime (fun a => (F a).last) enc encNat :=
  h.pos .id' (.const 0) ((h.sizeNat.comp (id'.prod (.const 0))).binary_sub' (.const 1))

theorem core_cost (h : Sized enc (fun a => (F a).B)) :
    ComputableInPolyTime (fun a => (F a).core) enc encGraph := by
  have hg : ComputableInPolyTime
      (fun a => ((F a).B.core.vertices,(F a).B.core.edges))
      enc (encProd Double.encTour encEdgeList) := h.core.of_enc_eq (fun _ => rfl)
  have hf : ComputableInPolyTime (fun a => ((F a).last,(F a).first)) enc encPair :=
    (last_cost h).prod (h.pos .id' (.const 0) (.const 0))
  have hs : ComputableInPolyTime (fun a => (F a).B.core.edges.filter
      (fun e => decide (e ≠ ((F a).last,(F a).first)))) enc encEdgeList := by
    apply filterWithInput hg.snd'
    have he := hf.comp (ComputableInPolyTime.fst enc encPair)
    have ht := ComputableInPolyTime.snd enc encPair
    fun_prop
  have hc : ComputableInPolyTime (fun a => (F a).chords) enc encEdgeList := by
    apply mapWithInput h.children
    exact (h.pos (.fst _ _) (.snd _ _) (.const 11)).prod
      (h.pos (.fst _ _) (.snd _ _) (.const 17))
  exact (hg.fst'.prod (hs.listAppend' hc)).of_enc_eq (fun _ => rfl)

theorem ends_cost (h : Sized enc (fun a => (F a).B)) :
    ComputableInPolyTime (fun a => (F a).ends) enc Double.encTour := by
  have ht : ComputableInPolyTime (fun a => (F a).tipList) enc Double.encTour := by
    unfold tipList
    apply flatMapWithInput h.children
    have hx := ComputableInPolyTime.fst enc encNat
    have hi := ComputableInPolyTime.snd enc encNat
    have ha := h.pos hx hi (.const 11)
    have hb := h.pos hx hi (.const 17)
    fun_prop
  have hw : ComputableInPolyTime (fun a => (F a).B.free.filter
      (fun i => !((F a).tipList.contains i))) enc Double.encTour := by
    apply filterWithInput h.free
    have hx := ht.comp (ComputableInPolyTime.fst enc encNat)
    fun_prop
  have hf : ComputableInPolyTime (fun a => (F a).first) enc encNat := h.pos .id' (.const 0) (.const 0)
  unfold ends
  fun_prop

theorem efficient (h : Sized enc (fun a => (F a).B))
    (A : ∀ x, PairedEnds (F x))
    (hw : ComputableInPolyTime (fun a => (A a).W) enc encEdgeList)
    (hd : ComputableInPolyTime (fun a => (A a).D) enc encEdgeList) :
    Efficient enc (fun a => (A a).wiring) := by
  have hx := ComputableInPolyTime.fst enc encNat
  have hi := decode_cost.comp (ComputableInPolyTime.snd enc encNat)
  exact ⟨core_cost h,.const 1,.const 0,
    (ComputableInPolyTime.map port_cost).comp (ends_cost h),
    port_cost.comp (partner_poly hi ((compress_poly hw hd).comp hx)),
    ite_decide (hi.decide_eq' (.const 1)) ((last_cost h).comp hx) hi⟩

end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.efficient
