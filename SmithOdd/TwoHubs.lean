module

public import SmithOdd.PPAHardness

@[expose] public section

/-!
The ordinary SMITH search reduction can be restricted to graphs in which
all vertices outside the endpoints of one edge are cubic. The graph has
odd degrees everywhere. The exceptional edge is existential and adds no
data to either the input or the requested tour.
-/

namespace SmithOdd.TwoHubs
open Cslib.Complexity Turing.MultiTapeTM Undirected

def Shape (G : Graph) : Prop :=
  ∃ u v : {x // x ∈ G.vertices}, G.induced.Adj u v ∧
    G.induced.degree u = G.induced.degree v ∧
    ∀ x, x ≠ u → x ≠ v → G.induced.degree x = 3

abbrev Restricted := {x : Instance // Shape x.val.1}

def enc : Restricted ↪ List Bool where
  toFun x := encSMITH x.val
  inj' := fun _ _ h => Subtype.ext (encSMITH.injective h)

def Problem (x : Restricted) (w : List Bool) : Prop := SMITH_odd x.val w

theorem shape (L : Hub.Layout) : Shape L.M.doubled := by
  let M := L.M
  have hu := M.hu
  refine ⟨⟨Double.tag false M.u,(M.tag_mem false _).mpr hu⟩,
    ⟨Double.tag true M.u,(M.tag_mem true _).mpr hu⟩,?_,?_,?_⟩
  · exact (M.cross_adj false M.u M.u).mpr ⟨rfl,Or.inl rfl⟩
  · exact (M.degree_tag hu false).trans (M.degree_tag hu true).symm
  · rintro ⟨x,hx⟩ h₀ h₁
    obtain ⟨i,y,rfl⟩ := Double.tag_cases x
    have hy := (M.tag_mem i y).mp hx
    have ne : y ≠ M.u := by
      rintro rfl
      cases i
      · exact h₀ rfl
      · exact h₁ rfl
    refine (M.degree_tag hy i).trans ?_
    rw [← Hub.neighborhood_degree M.graph hy]
    rcases L.vertices _ hy with h|hp|hc
    · exact (ne h).elim
    · exact L.port_degree hp
    · exact L.core_degree _ hc

/-- Keep the concrete builder from hub expansion and doubling, so its
output proof can include the degree bound. The decoder accepts any tour. -/
theorem family {α : Type} (F : Hub.Family α) {e : α ↪ List Bool}
    (hf : F.Poly e) : SearchReducible e enc F.Change Problem := by
  let D : Decoder Double.encTour := Decoder.list Decoder.nat
  let f := fun x => F.input x
  let g := fun z : α × List Bool => Double.decode (f z.1,z.2)
  have fp : ComputableInPolyTime f e Double.encInput :=
    hf.wires.input hf.initial F.valid
  have gp : ComputableInPolyTime g (encProd e encBits) encBits :=
    Double.decode_poly.comp ((fp.comp (ComputableInPolyTime.fst e encBits)).prod
      (ComputableInPolyTime.snd e encBits))
  refine ⟨fun x => ⟨Double.build (f x),shape (F.wires x).layout⟩,
    fun z => Hub.encCode ((F.wires z.1).decode (D.decode (g z))),
    (Double.build_poly.comp fp).of_enc_eq (fun _ => rfl),
    (hf.wires.decode.comp ((ComputableInPolyTime.fst e encBits).prod
      (D.computableInPolyTime.comp gp))).of_enc_eq (fun _ => rfl),?_,?_⟩
  · intro x hx
    obtain ⟨r,hr⟩ := (F.new_iff x).mpr hx
    exact mem_searchDomain.mpr (((f x).M.doubled_iff (f x).odd (f x).route).mpr
      (F.complete x hr))
  · intro x w hw
    let q := Double.Marked.recover (f x).p
      (Graph.decodeVertexList (f x).M.doubled.vertices w)
    obtain ⟨ht,hm,hn⟩ := (f x).M.certificate_ok (f x).odd (f x).route hw
    change F.Change x (Hub.encCode ((F.wires x).decode (D.decode (Double.encTour q))))
    rw [D.decode_enc]
    exact ⟨_,F.sound x ht hm hn,rfl⟩

theorem fromCompiler (C : Compiler) (h : C.Poly) :
    SearchReducible encLeaf enc Leaf Problem :=
  normalize_reduction.trans (changes_reduction.trans
    ((C.to_states h.extract).trans (family C.family
       ⟨Hub.Seal.efficient (F := C.build) h.base h.tip,h.start⟩)))

theorem leaf_reduces : SearchReducible encLeaf enc Leaf Problem := by
  obtain ⟨M⟩ := Book.uniform
  obtain ⟨C⟩ := Book.trace_uniform M
  let F := fun z => Book.scheduled M z C
  have hp := Scheduled.poly F (Book.efficient M C)
  let B := RawCompiler.assemble (Scheduled.correct F)
  exact fromCompiler B.compiler (B.efficient (RawCompiler.efficient (Scheduled.correct F) hp))

theorem ppaHard : SearchHard @PPA enc Problem :=
  Leaf_searchComplete.2.trans leaf_reduces

/-- A graph with this extra promise still accepts every ordinary answer. -/
theorem toLists :
    SearchReducible enc enc Problem (fun x => ListAnswer x.val) := by
  let D : Decoder Double.encTour := .list .nat
  have proj : ComputableInPolyTime (fun x : Restricted => x.val) enc encSMITH :=
    .of_eq (fun _ => rfl)
  refine ⟨id,fun z => certificate z.1.val.val.1.vertices (D.decode z.2),.id',?_,?_,?_⟩
  · exact certificate_poly.comp ((proj.comp (ComputableInPolyTime.fst enc encBits)).prod
      (D.computableInPolyTime.comp (ComputableInPolyTime.snd enc encBits)))
  · intro x hx
    obtain ⟨p,hp⟩ := (hasWitness_iff x.val).mp (mem_searchDomain.mp hx)
    exact mem_searchDomain.mpr ⟨_,p,hp,rfl⟩
  · rintro x _ ⟨p,hp,rfl⟩
    change SMITH_odd x.val (certificate _ (D.decode (Double.encTour p)))
    rw [D.decode_enc]
    exact certificate_ok hp

theorem list_ppaHard : SearchHard @PPA enc (fun x => ListAnswer x.val) :=
  ppaHard.trans toLists

/-- State the degree guarantee, polynomial maps and all-tour quantifier
without a restricted target encoding or any special answer convention. -/
theorem all_instances_and_all_tours :
    ∃ (build : Input → Instance) (decode : Input × List ℕ → List Bool),
      ComputableInPolyTime build encLeaf encSMITH ∧
      ComputableInPolyTime decode (encProd encLeaf (encList encNat)) encBits ∧
      (∀ a, Shape (build a).val.1) ∧
      (∀ a, ∃ p, Another (build a) p) ∧
      (∀ a p, IsTour (build a).val.1 p →
        tourEdges p ≠ tourEdges (build a).val.2 → Leaf a (decode (a,p))) := by
  obtain ⟨f,g,hf,hg,hdom,hsol⟩ := leaf_reduces.trans toLists
  refine ⟨fun a => (f a).val,fun z => g (z.1,Double.encTour z.2),
    hf.of_enc_eq (fun _ => rfl),?_,fun a => (f a).property,?_,?_⟩
  · have he : ComputableInPolyTime Double.encTour (encList encNat) encBits :=
      (ComputableInPolyTime.id' (encIn := Double.encTour)).of_enc_eq (fun _ => rfl)
    exact hg.comp ((ComputableInPolyTime.fst encLeaf (encList encNat)).prod
      (he.comp (ComputableInPolyTime.snd encLeaf (encList encNat))))
  · intro a
    obtain ⟨_,p,hp,_⟩ := mem_searchDomain.mp
      (hdom a (mem_searchDomain.mpr (isTotalSearch_Leaf a)))
    exact ⟨p,hp⟩
  · exact fun a p ht hn => hsol a _ ⟨p,⟨ht,hn⟩,rfl⟩

end SmithOdd.TwoHubs
