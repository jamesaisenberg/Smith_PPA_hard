module

public import SmithOdd.HubState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Binary time bounds for both directions of the hub construction. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Double

@[fun_prop] theorem tourGraph_poly : ComputableInPolyTime tourGraph encTour encGraph :=
  ((ComputableInPolyTime.const (encOut := encTour) []).prod edges_poly).of_enc_eq fun _ => rfl

private theorem spokes_poly {α : Type} {enc : α ↪ List Bool} {h : α → ℕ} {p : α → List ℕ}
    (hh : ComputableInPolyTime h enc encNat) (hp : ComputableInPolyTime p enc encTour) :
    ComputableInPolyTime (fun x => (p x).map fun z => (h x,z)) enc encEdgeList :=
  .mapWithInput hp ((hh.comp (.fst _ _)).prod (.snd _ _))

private theorem avoid_poly {α : Type} {enc : α ↪ List Bool} {G : α → Graph}
    {E : α → List (ℕ × ℕ)}
    (hg : ComputableInPolyTime G enc encGraph) (he : ComputableInPolyTime E enc encEdgeList) :
    ComputableInPolyTime (fun x => (E x).filter fun e => !(G x).adjBool e.1 e.2)
      enc encEdgeList := by
  apply ComputableInPolyTime.filterWithInput he
  have h := hg.comp (ComputableInPolyTime.fst enc (encProd encNat encNat))
  exact (ComputableInPolyTime.of_finite (fun b : Bool => !b)
    (encIn := encBool) (encOut := encBool)).comp (Graph.computableInPolyTime_adjBool_comp
      h (ComputableInPolyTime.snd _ _).fst' (ComputableInPolyTime.snd _ _).snd')

private theorem graph_parts {α : Type} {enc : α ↪ List Bool} {G : α → Graph}
    (hg : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => ((G x).vertices,(G x).edges)) enc
      (encProd encTour encEdgeList) := hg.of_enc_eq fun _ => rfl

/-- The source compiler supplies core labels and port wiring.
Neither the expanded graph nor a Hamiltonian order is required. -/
structure Efficient {α : Type} (enc : α ↪ List Bool) (W : α → Wiring) : Prop where
  core : ComputableInPolyTime (fun x => (W x).G) enc encGraph
  hub : ComputableInPolyTime (fun x => (W x).h) enc encNat
  start : ComputableInPolyTime (fun x => (W x).s) enc encNat
  ports : ComputableInPolyTime (fun x => (W x).P) enc encTour
  mate : ComputableInPolyTime (fun z : α × ℕ => (W z.1).mate z.2) (encProd enc encNat) encNat
  attach : ComputableInPolyTime (fun z : α × ℕ => (W z.1).attach z.2) (encProd enc encNat) encNat

namespace Efficient

variable {α : Type} {enc : α ↪ List Bool} {W : α → Wiring} (he : Efficient enc W)
include he

theorem expanded : ComputableInPolyTime (fun x => (W x).expanded) enc encGraph := by
  have hg := he.core
  have hh := he.hub
  have hs := he.start
  have hp := he.ports
  have hm : ComputableInPolyTime (fun x => (W x).P.map fun z => (z,(W x).mate z)) enc encEdgeList :=
    .mapWithInput hp ((ComputableInPolyTime.snd _ _).prod he.mate)
  have ht : ComputableInPolyTime (fun x => (W x).P.map fun z => (z,(W x).attach z)) enc encEdgeList :=
    .mapWithInput hp ((ComputableInPolyTime.snd _ _).prod he.attach)
  have hsp := spokes_poly hh hp
  have hv := (graph_parts hg).fst'
  have hed := (graph_parts hg).snd'
  unfold Wiring.expanded
  fun_prop

theorem decode : ComputableInPolyTime (fun x : α × List ℕ => (W x.1).decode x.2)
    (encProd enc encTour) encCode := by
  have hx := ComputableInPolyTime.fst enc encTour
  have hg := he.core.comp hx
  have hh := he.hub.comp hx
  have hp := he.ports.comp hx
  have ht := tourGraph_poly.comp (ComputableInPolyTime.snd enc encTour)
  have he' := avoid_poly ht (graph_parts hg).snd'
  have hp' : ComputableInPolyTime (fun a : α × List ℕ =>
      (W a.1).P.filter (fun z => (tourGraph a.2).adjBool (W a.1).h z))
      (encProd enc encTour) encTour := by
    apply ComputableInPolyTime.filterWithInput hp
    exact Graph.computableInPolyTime_adjBool_comp (ht.comp (.fst _ _)) (hh.comp (.fst _ _)) (.snd _ _)
  exact (listGetDWithInput hp' (.const 0) 0).prod he'

variable {d : α → Code} (hd : ComputableInPolyTime d enc encCode)
include hd

theorem droppedGraph :
    ComputableInPolyTime (fun x => (W x).droppedGraph (d x)) enc encGraph := by
  have hh := he.hub
  have hp := he.ports
  have ha := hd.fst'
  have hm := hd.snd'
  have ht := he.attach.comp ((ComputableInPolyTime.id' (encIn := enc)).prod ha)
  have hf : ComputableInPolyTime
      (fun x => (W x).P.filter (fun z => decide (z ≠ (d x).1))) enc encTour := by
    apply ComputableInPolyTime.filterWithInput hp
    have h := ha.comp (ComputableInPolyTime.fst enc encNat)
    fun_prop
  have hsp := spokes_poly hh hf
  unfold Wiring.droppedGraph
  fun_prop

theorem selectedGraph :
    ComputableInPolyTime (fun x => (W x).selectedGraph (d x)) enc encGraph := by
  have hg := he.expanded
  have hm := he.droppedGraph hd
  exact ((graph_parts hg).fst'.prod (avoid_poly hm (graph_parts hg).snd')).of_enc_eq fun _ => rfl

theorem order : ComputableInPolyTime (fun x => (W x).order (d x)) enc encTour :=
  Walk.traverse_poly (he.selectedGraph hd) he.hub he.start

theorem input (hvalid : ∀ x, (state (d x)).Valid (W x).layout) :
    ComputableInPolyTime (fun x => (W x).input (d x) (hvalid x)) enc encInput :=
  (he.expanded.prod ((he.hub.prod he.start).prod (he.order hd))).of_enc_eq fun _ => rfl

end Efficient
end SmithOdd.Hub
