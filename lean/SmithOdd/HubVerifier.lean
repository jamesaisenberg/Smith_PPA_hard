module
public import SmithOdd.DoublePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Check the target independently of the reduction. A solution can
be verified in polynomial time. Giving a plain list of tour vertices and
giving Frontier's quadratic bit certificate are interreducible. -/
@[expose] public section

namespace SmithOdd

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def verify (z : Instance × List Bool) :=
  decide (z.2.length = z.1.val.1.vertices.length ^ 2) &&
  HamCycle.verifier (z.1.val.1,z.2) &&
  !decide (tourEdges (Graph.decodeVertexList z.1.val.1.vertices z.2) = tourEdges z.1.val.2)

theorem verify_iff (x : Instance) (w : List Bool) : SMITH_odd x w ↔ verify (x,w) = true := by
  simp only [SMITH_odd,Another,IsTour,verify,HamCycle.verifier,Graph.verifyOrdering,
    Bool.and_eq_true,decide_eq_true_eq,Graph.enumeratesBool_eq_true_iff,
    Graph.cycleChainBool_eq_true_iff (Graph.adjBool_eq_true_iff x.val.1),Bool.not_eq_true',
    decide_eq_false_iff_not,and_assoc,ne_eq]

theorem raw_poly : ComputableInPolyTime (fun x : Instance => x.val) encSMITH encRaw :=
  (ComputableInPolyTime.id' (encIn := encSMITH)).of_enc_eq (fun _ => rfl)

theorem vertices_poly :
    ComputableInPolyTime (fun x : Instance => x.val.1.vertices) encSMITH Double.encTour :=
  encGraph_vertices_polyTime raw_poly.fst'

theorem decode_tour_poly :
    ComputableInPolyTime (fun z : Instance × List Bool =>
      Graph.decodeVertexList z.1.val.1.vertices z.2) (encProd encSMITH encBits) Double.encTour :=
  Graph.computableInPolyTime_decodeVertexList.comp
    ((vertices_poly.comp (.fst _ _)).prod (.snd _ _))

theorem verify_poly : ComputableInPolyTime verify (encProd encSMITH encBits) encBool := by
  have hx := ComputableInPolyTime.fst encSMITH encBits
  have hw := ComputableInPolyTime.snd encSMITH encBits
  have hv := (length_list encNat).comp (vertices_poly.comp hx)
  have hl := (length_list encBool).comp (bitsToList.comp hw)
  have he := hl.decide_eq' (unary_mul.comp (hv.prod hv))
  have hh := HamCycle.computableInPolyTime_verifier.comp ((raw_poly.fst'.comp hx).prod hw)
  have hd := Double.same_edges_poly.comp (decode_tour_poly.prod (raw_poly.snd'.comp hx))
  unfold verify
  simp only [pow_two]
  exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool × Bool => p.1 && p.2.1 && !p.2.2)
    (encIn := encProd encBool (encProd encBool encBool)) (encOut := encBool)).comp
    (he.prod (hh.prod hd))

theorem SMITH_odd_mem_FNP : SMITH_odd ∈ FNP encSMITH :=
  mem_FNP.mpr ⟨polyBalanced_searchGraph_iff.mp polyBalanced_SMITH_odd,verify,verify_poly,verify_iff⟩

def ListAnswer (x : Instance) (w : List Bool) := ∃ p, Another x p ∧ w = Double.encTour p

def certificate (V p : List ℕ) :=
  unaryBlocks V.length (V.length ^ 2) fun a => V.idxOf (p.getD a 0)

theorem certificate_ok {x : Instance} {p : List ℕ} (hp : Another x p) :
    SMITH_odd x (certificate x.val.1.vertices p) := by
  let V := x.val.1.vertices
  have hlen : p.length = V.dedup.length :=
    ((List.perm_ext_iff_of_nodup hp.1.1 (List.nodup_dedup V)).mpr fun v => by
      rw [List.mem_dedup]; exact hp.1.2.1 v).length_eq
  have hle : V.dedup.length ≤ V.length := (List.dedup_sublist V).length_le
  have he : Graph.decodeVertexList V (certificate V p) = p := by
    apply List.ext_getElem (by simp [Graph.decodeVertexList,hlen])
    intro a ha ha'
    have hx : V.idxOf p[a] < V.length :=
      List.idxOf_lt_length_iff.mpr ((hp.1.2.1 _).mp (List.getElem_mem _))
    have hc := countP_unaryBlocks (N := V.length ^ 2)
      (f := fun a => V.idxOf (p.getD a 0)) (a := a)
      (by simpa [List.getD_eq_getElem?_getD,ha'] using hx.le)
      (by rw [pow_two]; exact Nat.mul_le_mul le_rfl (by omega))
    simp only [Graph.decodeVertexList,List.getElem_map,List.getElem_range,certificate,hc]
    simp [List.getD_eq_getElem?_getD,ha',hx,List.getElem_idxOf]
  exact ⟨length_unaryBlocks ..,he.symm ▸ hp⟩


theorem certificate_poly :
    ComputableInPolyTime (fun z : Instance × List ℕ => certificate z.1.val.1.vertices z.2)
      (encProd encSMITH Double.encTour) encBits := by
  have hx := ComputableInPolyTime.fst (encProd encSMITH Double.encTour) encUnary
  have hj := ComputableInPolyTime.snd (encProd encSMITH Double.encTour) encUnary
  have hs := vertices_poly.comp (ComputableInPolyTime.fst encSMITH Double.encTour)
  have hp := ComputableInPolyTime.snd encSMITH Double.encTour
  have hm := (length_list encNat).comp hs
  have hu := hm.comp hx
  have hd := listGetDWithInput (hp.comp hx) (hj.unary_div' hu) 0
  have hi := idxOfWithInput (hs.comp hx) hd
  simp only [certificate,unaryBlocks,pow_two]
  exact listToBits.comp (mapWithInput (ComputableInPolyTime.range.comp
    (unary_mul.comp (hm.prod hm))) ((unary_to_binary.comp (hj.unary_mod' hu)).binary_lt'
      (unary_to_binary.comp hi)))

theorem list_reduces :
    SearchReducible encSMITH encSMITH ListAnswer SMITH_odd := by
  refine ⟨id,fun z => Double.encTour (Graph.decodeVertexList z.1.val.1.vertices z.2),.id',
    decode_tour_poly.of_enc_eq (fun _ => rfl),?_,?_⟩
  · intro x hx
    obtain ⟨_,p,hp,_⟩ := mem_searchDomain.mp hx
    exact mem_searchDomain.mpr ⟨_,certificate_ok hp⟩
  · exact fun x w hw => ⟨_,hw.2,rfl⟩

theorem reduces_list :
    SearchReducible encSMITH encSMITH SMITH_odd ListAnswer := by
  let D : Decoder Double.encTour := .list .nat
  refine ⟨id,fun z => certificate z.1.val.1.vertices (D.decode z.2),.id',?_,?_,?_⟩
  · exact certificate_poly.comp ((ComputableInPolyTime.fst encSMITH encBits).prod
      (D.computableInPolyTime.comp (ComputableInPolyTime.snd encSMITH encBits)))
  · intro x hx
    obtain ⟨p,hp⟩ := (hasWitness_iff x).mp (mem_searchDomain.mp hx)
    exact mem_searchDomain.mpr ⟨_,p,hp,rfl⟩
  · rintro x _ ⟨p,hp,rfl⟩
    change SMITH_odd x (certificate _ (D.decode (Double.encTour p)))
    rw [D.decode_enc]
    exact certificate_ok hp

theorem hardness_iff_list : HardnessGoal ↔ SearchHard @PPAD encSMITH ListAnswer :=
  ⟨fun h => h.trans reduces_list,fun h => h.trans list_reduces⟩

end SmithOdd
