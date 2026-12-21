import MainTheorem
import PlainTour

/-! Exactly two vertices of degree greater than three, with no extra
vertex labels supplied to the solver. Both answer conventions are covered. -/
namespace SmithOdd.StrictHubs
open Cslib.Complexity Turing.MultiTapeTM Short Short.Geometry

abbrev Input := {x : Instance // ∃ d > 3, Odd d ∧ Hubs x.val.1 d}
def enc : Input ↪ List Bool where
  toFun x := encSMITH x.val
  inj' := fun _ _ h => Subtype.ext (encSMITH.injective h)
def problem (x : Input) := SMITH_odd x.val
def plain (x : Input) := ListAnswer x.val

theorem strict (M : Networks) (a : Undirected.Input) :
    ∃ d > 3, Odd d ∧ Hubs (build M a).val.1 d := by
  obtain ⟨_,_,_,d,ho,hl,hh⟩ := output_bounds M a
  have hs : 6 ≤ Short.Tape.size M (Undirected.normalize a) := by
    unfold Short.Tape.size Short.Tape.T Short.Tape.stop Short.Tape.spanR leftSize rightSize
    omega
  exact ⟨d,by omega,ho,hh⟩

theorem restrict {R : Instance → List Bool → Prop} (h : R ∈ PPA encSMITH) :
    (fun x : Input => R x.val) ∈ PPA enc := by
  have he : ComputableInPolyTime (fun x : Input => x.val) enc encSMITH :=
    (ComputableInPolyTime.id' (encIn:=enc)).of_enc_eq (fun _ => rfl)
  have hr : SearchReducible enc encSMITH (fun x : Input => R x.val) R :=
    ⟨fun a => a.val, Prod.snd, he, .snd _ _, fun _ hx => hx, fun _ _ hw => hw⟩
  obtain ⟨⟨p,hp⟩,V,hV,hv⟩ := mem_FNP.mp (mem_PPA.mp h).1
  exact hr.mem_PPA (mem_FNP.mpr ⟨⟨p,fun a w hw => hp a.val w hw⟩,fun z => V (z.1.val,z.2),
    hV.comp ((he.comp (.fst _ _)).prod (.snd _ _)),fun a w => hv a.val w⟩) h

theorem reduces : SearchReducible encLeaf enc Leaf problem := by
  obtain ⟨M,F,D,hF,_,hb,hd,_,_,_,hall⟩ := main
  have shape (a) : ∃ d > 3, Odd d ∧ Hubs (F a).val.1 d := by
    rw [hF]
    exact strict M a
  let f : Undirected.Input → Input := fun a => ⟨F a,shape a⟩
  have hf : ComputableInPolyTime f encLeaf enc := hb.of_enc_eq fun _ => rfl
  have hx := ComputableInPolyTime.fst encLeaf encBits
  have hw := ComputableInPolyTime.snd encLeaf encBits
  have hp := decode_tour_poly.comp ((hb.comp hx).prod hw)
  have hg := hd.comp (hx.prod hp)
  refine SearchReducible.of_isTotalSearch (mem_TFNP.mp
    (PPA_subset_TFNP (restrict SMITH_odd_mem_PPA))).2 hf hg ?_
  intro a w h
  exact hall a _ h.2.1 h.2.2

theorem to_plain : SearchReducible enc enc problem plain := by
  let D : Decoder Double.encTour := .list .nat
  have he : ComputableInPolyTime (fun x : Input => x.val) enc encSMITH :=
    (ComputableInPolyTime.id' (encIn:=enc)).of_enc_eq (fun _ => rfl)
  refine SearchReducible.of_isTotalSearch
    (mem_TFNP.mp (PPA_subset_TFNP (restrict Plain.in_PPA))).2
    (f:=id) (g:=fun z => certificate z.1.val.val.1.vertices (D.decode z.2)) .id' ?_ ?_
  · exact certificate_poly.comp ((he.comp (.fst _ _)).prod
      (D.computableInPolyTime.comp (.snd _ _)))
  · rintro x _ ⟨p,hp,rfl⟩
    change SMITH_odd x.val (certificate _ (D.decode (Double.encTour p)))
    rw [D.decode_enc]
    exact certificate_ok hp

theorem ppaComplete : SearchComplete @PPA enc problem :=
  ⟨restrict SMITH_odd_mem_PPA,Leaf_searchComplete.2.trans reduces⟩

theorem plainComplete : SearchComplete @PPA enc plain :=
  ⟨restrict Plain.in_PPA,ppaComplete.2.trans to_plain⟩
end SmithOdd.StrictHubs

#print axioms SmithOdd.StrictHubs.ppaComplete
#print axioms SmithOdd.StrictHubs.plainComplete
