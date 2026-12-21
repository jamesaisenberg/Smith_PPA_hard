import EdgeCount

/-! The two-edge splice, at the level of unoriented edge sets.
The two routes need not be the same. In particular every ordered pair
of leaves occurs in the final graph, including the diagonal pairs. -/
namespace SmithOdd.Double
open Cslib.Complexity

def cycles (G : Graph) := {E // ∃ p, IsTour G p ∧ tourEdges p = E}
def markedCycles (G : Marked) :=
  {E // ∃ p, IsTour G.graph p ∧ G.mark ∈ tourEdges p ∧ tourEdges p = E}
def glue (p q : List ℕ) := p.map (tag false) ++ q.reverse.map (tag true)

namespace Marked
variable (M : Marked)

/-- The two cross edges join the ends of the two routes. Adapted from
SmithOdd.Double.Marked.splice_valid in SmithOdd/DoubleTour.lean. -/
theorem glue_valid {p q : List ℕ} (h : M.Route p) (k : M.Route q) :
    IsTour M.doubled (glue p q) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨h.original.1.map (tag_inj _), (List.nodup_reverse.mpr k.original.1).map (tag_inj _),?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp
  · intro v
    obtain ⟨i,x,rfl⟩ := tag_cases v
    cases i <;> simp [glue,h.original.2.1,k.original.2.1]
  · have hlen := h.original.2.2.1
    simp only [glue,List.length_map,List.length_append,List.length_reverse]
    omega
  · have ha : (p.map (tag false)).IsChain M.doubled.toSimpleGraph.Adj :=
      (List.isChain_map _).mpr (h.internal.imp fun _ _ he => (M.same_adj false _ _).mpr he)
    have hb : (q.reverse.map (tag true)).IsChain M.doubled.toSimpleGraph.Adj := by
      rw [List.map_reverse,List.isChain_reverse]
      exact (List.isChain_map _).mpr (k.internal.imp fun _ _ he => ((M.same_adj true _ _).mpr he).symm)
    have hpath : (glue p q).IsChain M.doubled.toSimpleGraph.Adj := by
      apply ha.append hb
      simp only [List.getLast?_map,List.head?_map,List.head?_reverse,h.ends,k.ends,Option.map_some,
        Option.mem_def,Option.some.injEq]
      rintro x rfl y rfl
      exact (M.cross_adj false _ _).mpr ⟨rfl,Or.inr rfl⟩
    have hs : (glue p q).head? = some (tag false M.u) := by
      simp [glue,List.head?_append,h.begins]
    have he : (glue p q).getLast? = some (tag true M.u) := by
      simp [glue,List.getLast?_append,k.begins]
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hs
    rw [ht,Cycle.chain_coe_cons, ← List.cons_append, ← ht]
    apply hpath.append (List.IsChain.singleton _)
    rw [he]
    simp only [List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro x rfl y rfl
    exact (M.cross_adj true _ _).mpr ⟨rfl,Or.inl rfl⟩

theorem glue_left (p q : List ℕ) : project false (glue p q) = p := by
  simp [project,glue,List.filter_map,Function.comp_def]
theorem glue_right (p q : List ℕ) : project true (glue p q) = q.reverse := by
  simp [project,glue,List.filter_map,Function.comp_def]

end Marked

namespace Input
open Marked
variable (X : Input)

noncomputable def sideCycle (i : Bool) (E : cycles X.M.doubled) : markedCycles X.M :=
  let h := X.M.project_ok X.route.original E.2.choose_spec.1 i
  ⟨tourEdges (project i E.2.choose),_,h.1,h.2,rfl⟩

theorem sideCycle_spec {p : List ℕ} (hp : IsTour X.M.doubled p)
    (E : cycles X.M.doubled) (he : tourEdges p = E.val) (i : Bool) :
    (X.sideCycle i E).val = tourEdges (project i p) := by
  have hf := X.M.filtered_ext X.route.original E.2.choose_spec.1 hp i
    (E.2.choose_spec.2.trans he.symm)
  simp only [sideCycle,project,edge_map,hf]

noncomputable def split (E : cycles X.M.doubled) := (X.sideCycle false E, X.sideCycle true E)

theorem split_bijective : Function.Bijective X.split := by
  constructor
  · intro E F h
    obtain ⟨p,hp,he⟩ := E.2
    obtain ⟨q,hq,hf⟩ := F.2
    have eq (i : Bool) : tourEdges (p.filter (keep i)) = tourEdges (q.filter (keep i)) := by
      have hi : X.sideCycle i E = X.sideCycle i F := by
        cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      have hh := (X.sideCycle_spec hp E he i).symm.trans
        ((congrArg Subtype.val hi).trans (X.sideCycle_spec hq F hf i))
      rw [← retag i p,← retag i q,edge_map,edge_map,hh]
    apply Subtype.ext
    rw [← he,← hf]
    by_contra hn
    exact (Cut.changed_side (X.M.side false X.route.original) (X.M.side true X.route.original)
      (X.M.cover X.route.original) hp hq hn).elim (fun h => h (eq false)) (fun h => h (eq true))
  · rintro ⟨E,F⟩
    obtain ⟨p,hp,hm,he⟩ := E.2
    obtain ⟨q,hq,hn,hf⟩ := F.2
    obtain ⟨a,ha,ea⟩ := X.M.exists_route hp hm
    obtain ⟨b,hb,eb⟩ := X.M.exists_route hq hn
    have ht := X.M.glue_valid ha hb
    let D : cycles X.M.doubled := ⟨tourEdges (glue a b),_,ht,rfl⟩
    refine ⟨D, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (X.sideCycle false D).val = E.val
      rw [X.sideCycle_spec ht D rfl,glue_left,ea,he]
    · change (X.sideCycle true D).val = F.val
      rw [X.sideCycle_spec ht D rfl,glue_right,edge_reverse (le_trans (by decide) hb.original.2.2.1),eb,hf]

noncomputable def splice_equiv :
    cycles X.M.doubled ≃ markedCycles X.M × markedCycles X.M :=
  Equiv.ofBijective _ X.split_bijective

end Input
end SmithOdd.Double

namespace SmithOdd.Short.Geometry
open Undirected Double
noncomputable def doubled_equiv (M : Networks) (z : Known) :
    cycles (outputGraph M z) ≃ {u // goodLeaf z.val u} × {u // goodLeaf z.val u} :=
  let X := (family M).input z
  let e : markedCycles X.M ≃ {u // goodLeaf z.val u} :=
    (Equiv.subtypeEquivRight (fun _ => by
      constructor
      · rintro ⟨p,hp,hm,he⟩
        exact ⟨p,⟨hp,hm⟩,he⟩
      · rintro ⟨p,hp,he⟩
        exact ⟨p,hp.1,hp.2,he⟩)).trans (marked_equiv M z).symm
  X.splice_equiv.trans (Equiv.prodCongr e e)
end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.doubled_equiv
