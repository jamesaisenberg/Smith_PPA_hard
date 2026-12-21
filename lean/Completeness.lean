import StrictHubs
import MainTheorem
import ListVersion
import PairedTours

/-! The completeness corollary for ordinary odd-degree SMITH and the
two-hub restriction. The two exceptional vertices are not marked in the input. -/
namespace SmithOdd
open Cslib.Complexity Turing.MultiTapeTM

theorem SMITH_odd_ppaComplete : SearchComplete @PPA encSMITH SMITH_odd :=
  ⟨SMITH_odd_mem_PPA,Short.Geometry.ppaHard⟩

namespace TwoHubs

theorem erase_cost : ComputableInPolyTime (fun x : Restricted => x.val) enc encSMITH :=
  (ComputableInPolyTime.id' (encIn:=enc)).of_enc_eq (fun _ => rfl)

theorem in_FNP : Problem ∈ FNP enc := by
  obtain ⟨p,hp⟩ := polyBalanced_searchGraph_iff.mp polyBalanced_SMITH_odd
  refine mem_FNP.mpr ⟨⟨p,fun a w h => hp a.val w h⟩,fun z => verify (z.1.val,z.2),?_,
    fun a w => verify_iff a.val w⟩
  exact verify_poly.comp ((erase_cost.comp (.fst _ _)).prod (.snd _ _))

theorem in_PPA : Problem ∈ PPA enc := by
  have h : SearchReducible enc encSMITH Problem SMITH_odd :=
    ⟨fun a => a.val, Prod.snd, erase_cost, .snd _ _, fun _ hx => hx, fun _ _ hw => hw⟩
  exact h.mem_PPA in_FNP SMITH_odd_mem_PPA

theorem ppaComplete : SearchComplete @PPA enc Problem :=
  ⟨in_PPA,Short.Geometry.twoHubHard⟩

end TwoHubs
/-- The ordinary and strict two-hub problems in the literal list convention. -/
theorem list_corollary :
    SearchComplete @PPA encSMITH ListAnswer ∧
      SearchComplete @PPA StrictHubs.enc StrictHubs.plain :=
  ⟨Plain.ppaComplete,StrictHubs.plainComplete⟩

end SmithOdd
#print axioms SmithOdd.SMITH_odd_ppaComplete
#print axioms SmithOdd.TwoHubs.ppaComplete
