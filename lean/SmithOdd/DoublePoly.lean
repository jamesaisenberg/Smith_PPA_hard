module

public import SmithOdd.DoubleTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Polynomial-time reduction from marked SMITH to ordinary odd SMITH. -/

@[expose] public section

namespace SmithOdd.Double

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encTour := encList encNat

/-- The supplied tour is given in the orientation with the mark last. -/
structure Input where
  M : Marked
  p : List ℕ
  odd : AllOdd M.graph
  route : M.Route p

def encInput : Input ↪ List Bool where
  toFun x := encProd encGraph (encProd (encProd encNat encNat) encTour)
    (x.M.graph, (x.M.u,x.M.v), x.p)
  inj' := by
    rintro ⟨⟨g,u,v,hu,hv,hm⟩,p,ho,hp⟩ ⟨⟨g',u',v',hu',hv',hm'⟩,p',ho',hp'⟩ h
    have he := (encProd encGraph (encProd (encProd encNat encNat) encTour)).injective h
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,⟨rfl,rfl⟩,rfl⟩
    rfl

def MarkedSmith (x : Input) (w : List Bool) : Prop :=
  ∃ q, IsTour x.M.graph q ∧ x.M.mark ∈ tourEdges q ∧
    tourEdges q ≠ tourEdges x.p ∧ w = encTour q

def build (x : Input) : Instance := x.M.output x.odd x.route

def decode (z : Input × List Bool) : List Bool :=
  encTour (Marked.recover z.1.p (Graph.decodeVertexList z.1.M.doubled.vertices z.2))

private theorem input_data :
    ComputableInPolyTime (fun x : Input => (x.M.graph,(x.M.u,x.M.v),x.p)) encInput
      (encProd encGraph (encProd (encProd encNat encNat) encTour)) :=
  .of_eq (fun _ => rfl)

@[fun_prop] theorem graph_poly :
    ComputableInPolyTime (fun x : Input => x.M.graph) encInput encGraph :=
  input_data.fst'

@[fun_prop] theorem u_poly :
    ComputableInPolyTime (fun x : Input => x.M.u) encInput encNat :=
  input_data.snd'.fst'.fst'

@[fun_prop] theorem v_poly :
    ComputableInPolyTime (fun x : Input => x.M.v) encInput encNat :=
  input_data.snd'.fst'.snd'

@[fun_prop] theorem p_poly :
    ComputableInPolyTime Input.p encInput encTour := input_data.snd'.snd'

@[fun_prop] theorem tag_poly (i : Bool) : ComputableInPolyTime (tag i) encNat encNat := by
  unfold tag
  fun_prop

@[fun_prop] theorem base_poly : ComputableInPolyTime base encNat encNat := by
  unfold base
  fun_prop

@[fun_prop] theorem keep_poly (i : Bool) : ComputableInPolyTime (keep i) encNat encBool := by
  exact ((ComputableInPolyTime.binary_mod' .id' (.const 2)).decide_eq' (.const 1)).decide_eq' (.const i)

@[fun_prop] theorem splice_poly : ComputableInPolyTime splice encTour encTour := by
  unfold splice
  fun_prop

@[fun_prop] theorem project_poly (i : Bool) :
    ComputableInPolyTime (Marked.project i) encTour encTour := by
  unfold Marked.project
  fun_prop

@[fun_prop] theorem edges_poly :
    ComputableInPolyTime (fun x : List ℕ => x.zip (x.drop 1 ++ x.take 1)) encTour encEdgeList := by
  exact (ComputableInPolyTime.zip encNat encNat).comp (.prod .id' (by fun_prop))


private def pairEq (e d : ℕ × ℕ) :=
  decide (e = d) || decide (e = d.swap)

private theorem pairEq_iff (e d : ℕ × ℕ) :
    pairEq e d = true ↔ s(e.1,e.2) = s(d.1,d.2) := by
  rcases e with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  simp [pairEq]

private def pairs (p : List ℕ) := p.zip (p.drop 1 ++ p.take 1)

private def contained (p q : List (ℕ × ℕ)) : Bool :=
  p.all fun e => q.any (pairEq e)

private theorem contained_iff (p q : List ℕ) :
    contained (pairs p) (pairs q) = true ↔ tourEdges p ⊆ tourEdges q := by
  simp only [contained, List.all_eq_true,List.any_eq_true,pairEq_iff]
  constructor
  · intro h e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨d',hd',hde⟩ := h d hd
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d',hd',hde.symm⟩)
  · intro h d hd
    have he := h (show s(d.1,d.2) ∈ tourEdges p from
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩))
    obtain ⟨e,he,hee⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact ⟨e,he,hee.symm⟩

private theorem contained_poly :
    ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => contained x.1 x.2)
      (encProd encEdgeList encEdgeList) encBool := by
  unfold contained pairEq
  simp only [Prod.swap]
  fun_prop

theorem same_edges_poly :
    ComputableInPolyTime (fun x : List ℕ × List ℕ => decide (tourEdges x.1 = tourEdges x.2))
      (encProd encTour encTour) encBool := by
  have he : ∀ p q : List ℕ, decide (tourEdges p = tourEdges q) =
      (contained (pairs p) (pairs q) && contained (pairs q) (pairs p)) := by
    intro p q
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.and_eq_true,contained_iff,contained_iff]
    exact ⟨fun h => ⟨h.le,h.ge⟩, fun h => Finset.Subset.antisymm h.1 h.2⟩
  simp only [he]
  have h1 := edges_poly.comp (ComputableInPolyTime.fst encTour encTour)
  have h2 := edges_poly.comp (ComputableInPolyTime.snd encTour encTour)
  have hl := contained_poly.comp (h1.prod h2)
  have hr := contained_poly.comp (h2.prod h1)
  exact (ComputableInPolyTime.of_finite (fun x : Bool × Bool => x.1 && x.2)
    (encIn := encProd encBool encBool) (encOut := encBool)).comp (hl.prod hr)


theorem recover_poly :
    ComputableInPolyTime (fun z : List ℕ × List ℕ => Marked.recover z.1 z.2)
      (encProd encTour encTour) encTour := by
  have eq : ∀ p q : List ℕ, Marked.recover p q =
      if decide (tourEdges (Marked.project false q) = tourEdges p)
      then Marked.project true q else Marked.project false q := by
    intro p q
    unfold Marked.recover Marked.select
    cases decide (tourEdges (Marked.project false q) = tourEdges p) <;> rfl
  simp only [eq]
  have hx := ComputableInPolyTime.fst encTour encTour
  have hy := ComputableInPolyTime.snd encTour encTour
  have hl := (project_poly false).comp hy
  exact .ite (same_edges_poly.comp (hl.prod hx)) ((project_poly true).comp hy) hl

theorem doubled_vertices_poly :
    ComputableInPolyTime (fun x : Input => x.M.doubled.vertices) encInput encTour := by
  simp only [Marked.doubled]
  fun_prop

theorem unmarked_poly :
    ComputableInPolyTime (fun x : Input × (ℕ × ℕ) => x.1.M.unmarked x.2)
      (encProd encInput (encProd encNat encNat)) encBool := by
  have he : ∀ (M : Marked) e, M.unmarked e = !pairEq e (M.u,M.v) := by
    intro M e
    rw [Bool.eq_iff_iff, Bool.not_eq_true',← Bool.not_eq_true, pairEq_iff]
    exact decide_eq_true_iff
  simp only [he,pairEq,Prod.swap]
  have hf := ComputableInPolyTime.fst encInput (encProd encNat encNat)
  have hu := u_poly.comp hf
  have hv := v_poly.comp hf
  have hs := ComputableInPolyTime.snd encInput (encProd encNat encNat)
  exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => !(p.1 || p.2))
    (encIn := encProd encBool encBool) (encOut := encBool)).comp
      ((hs.decide_eq' (hu.prod hv)).prod (hs.decide_eq' (hv.prod hu)))

theorem inside_poly (i : Bool) :
    ComputableInPolyTime (fun x : Input => x.M.inside i) encInput encEdgeList := by
  have ht : ComputableInPolyTime
      (fun x : Input => x.M.graph.edges.filter x.M.unmarked) encInput encEdgeList :=
    .filterWithInput (by fun_prop) unmarked_poly
  unfold Marked.inside
  have hh : ComputableInPolyTime (Prod.map (tag i) (tag i)) (encProd encNat encNat)
      (encProd encNat encNat) :=
    ((tag_poly i).comp (.fst _ _)).prod ((tag_poly i).comp (.snd _ _))
  fun_prop

theorem doubled_poly : ComputableInPolyTime (fun x : Input => x.M.doubled) encInput encGraph := by
  have h0 := inside_poly false
  have h1 := inside_poly true
  unfold Marked.doubled
  fun_prop

theorem build_poly : ComputableInPolyTime build encInput encSMITH :=
  (doubled_poly.prod (splice_poly.comp p_poly)).of_enc_eq fun _ => rfl

theorem decode_poly :
    ComputableInPolyTime decode (encProd encInput encBits) encBits := by
  have hx := ComputableInPolyTime.fst encInput encBits
  have hy := ComputableInPolyTime.snd encInput encBits
  have hv := Graph.computableInPolyTime_decodeVertexList.comp
    ((doubled_vertices_poly.comp hx).prod hy)
  exact (recover_poly.comp ((p_poly.comp hx).prod hv)).of_enc_eq fun _ => rfl

/-- An actual polynomial-time search reduction on the specified encodings. -/
theorem reduction : SearchReducible encInput encSMITH MarkedSmith SMITH_odd := by
  refine ⟨build,decode,build_poly,decode_poly,?_,?_⟩
  · intro x hx
    obtain ⟨_,q,hq,hm,hne,_⟩ := mem_searchDomain.mp hx
    exact mem_searchDomain.mpr ((x.M.doubled_iff x.odd x.route).mpr ⟨q,hq,hm,hne⟩)
  · intro x w hw
    obtain ⟨ht,hm,he⟩ := x.M.certificate_ok x.odd x.route hw
    exact ⟨_,ht,hm,he,rfl⟩

theorem hardness_of_marked (h : SearchHard @PPAD encInput MarkedSmith) : HardnessGoal :=
  h.trans reduction

end SmithOdd.Double
