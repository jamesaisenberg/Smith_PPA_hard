module

public import Membership
public import ListVersion

@[expose] public section

/-! Completeness when an answer is the binary encoding of a list of
vertex labels. We check the full encoding to reject noncanonical names. -/
namespace SmithOdd
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Plain
def D : Decoder Double.encTour := .list .nat

def test (x : Instance) (p : List ℕ) :=
  Graph.enumeratesBool x.val.1.vertices p && decide (3 ≤ p.length) &&
  Graph.cycleChainBool x.val.1.adjBool p && !decide (tourEdges p = tourEdges x.val.2)

theorem test_iff (x : Instance) (p : List ℕ) : test x p = true ↔ Another x p := by
  simp only [test,Another,IsTour,Bool.and_eq_true,decide_eq_true_eq,
    Graph.enumeratesBool_eq_true_iff,Graph.cycleChainBool_eq_true_iff (Graph.adjBool_eq_true_iff x.val.1),
    Bool.not_eq_true',decide_eq_false_iff_not,and_assoc,ne_eq]

def check (z : Instance × List Bool) : Bool :=
  let p := D.decode z.2
  decide (z.2 = Double.encTour p) && test z.1 p

theorem check_iff (x : Instance) (w : List Bool) : ListAnswer x w ↔ check (x,w) = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,test_iff]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [D.decode_enc]
    exact ⟨rfl,hp⟩
  · exact fun h => ⟨_,h.2,h.1⟩

theorem check_cost : ComputableInPolyTime check (encProd encSMITH encBits) encBool := by
  have hx := ComputableInPolyTime.fst encSMITH encBits
  have hw := ComputableInPolyTime.snd encSMITH encBits
  have hp := D.computableInPolyTime.comp hw
  have he : ComputableInPolyTime (fun z : Instance × List Bool => Double.encTour (D.decode z.2))
      (encProd encSMITH encBits) encBits := hp.of_enc_eq (fun _ => rfl)
  have hv := Graph.computableInPolyTime_enumeratesBool.comp ((vertices_poly.comp hx).prod hp)
  have hn := unary_le' (.const 3) ((length_list encNat).comp hp)
  have hj := ComputableInPolyTime.fst (encProd (encProd encSMITH encBits) encNat) encNat
  have hi := ComputableInPolyTime.fst (encProd encSMITH encBits) encNat
  have hg := (raw_poly.fst'.comp hx).comp (hi.comp hj)
  have hc := Graph.computableInPolyTime_cycleChainBool
    (r:=fun z : Instance × List Bool => z.1.val.1.adjBool)
    (Graph.computableInPolyTime_adjBool.comp ((hg.prod
      ((ComputableInPolyTime.snd (encProd encSMITH encBits) encNat).comp hj)).prod (.snd _ _))) hp
  have hd := Double.same_edges_poly.comp (hp.prod (raw_poly.snd'.comp hx))
  exact bool_and' (hw.decide_eq' he) (bool_and' (bool_and' (bool_and' hv hn) hc)
    ((ComputableInPolyTime.of_finite Bool.not (encIn:=encBool) (encOut:=encBool)).comp hd))

theorem bound (x : Instance) (w : List Bool) (h : ListAnswer x w) :
    w.length ≤ (encSMITH x).length := by
  obtain ⟨p,hp,rfl⟩ := h
  have hq := x.property.2
  have e : p.Perm x.val.2 := (List.perm_ext_iff_of_nodup hp.1.1 hq.1).mpr
    fun a => (hp.1.2.1 a).trans (hq.2.1 a).symm
  refine le_trans ?_ (length_le_encProd_right encGraph Double.encTour x.val)
  unfold Double.encTour
  rw [length_encList,length_encList]
  exact (List.Perm.sum_eq (e.map _)).le

theorem in_FNP : ListAnswer ∈ FNP encSMITH := by
  exact mem_FNP.mpr ⟨⟨Polynomial.X,fun x w h => by rw [Polynomial.eval_X];exact bound x w h⟩,
    check,check_cost,check_iff⟩

theorem in_PPA : ListAnswer ∈ PPA encSMITH :=
  list_reduces.mem_PPA in_FNP SMITH_odd_mem_PPA

theorem ppaComplete : SearchComplete @PPA encSMITH ListAnswer :=
  ⟨in_PPA,Short.Geometry.list_ppaHard⟩

end Plain
end SmithOdd
