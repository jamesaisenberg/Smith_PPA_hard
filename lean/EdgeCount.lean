import DirectMaps
/-! The edge count is for the induced simple graph, so orientation and
the choice of an edge list do not affect it. -/
namespace SmithOdd.Short.Geometry
open Hub Undirected Cslib.Complexity Short.Tape

def Hubs (G : Graph) (k : ℕ) :=
  ∃ u v : {x // x ∈ G.vertices}, G.induced.Adj u v ∧
    G.induced.degree u = k ∧ G.induced.degree v = k ∧
    ∀ x, x ≠ u → x ≠ v → G.induced.degree x = 3

theorem hubs_of_layout (L : Hub.Layout) (k : ℕ) (h : (neighborhood L.M.graph L.M.u).card = k) :
    Hubs L.M.doubled k := by
  let G := L.M
  have hu := G.hu
  have hd (i) : G.doubled.induced.degree ⟨Double.tag i G.u,(G.tag_mem i _).mpr hu⟩ = k :=
    (G.degree_tag hu i).trans ((neighborhood_degree _ hu).symm.trans h)
  refine ⟨⟨Double.tag false G.u,(G.tag_mem false _).mpr hu⟩,
    ⟨Double.tag true G.u,(G.tag_mem true _).mpr hu⟩,
    (G.cross_adj false G.u G.u).mpr ⟨rfl,.inl rfl⟩,hd false,hd true,?_⟩
  rintro ⟨x,hx⟩ h₀ h₁
  obtain ⟨j,y,rfl⟩ := Double.tag_cases x
  have hy := (G.tag_mem j y).mp hx
  have ne : y ≠ G.u := by
    rintro rfl
    cases j
    · exact h₀ rfl
    · exact h₁ rfl
  refine (G.degree_tag hy j).trans ?_
  rw [← neighborhood_degree G.graph hy]
  rcases L.vertices _ hy with h|hp|hc
  · exact (ne h).elim
  · exact L.port_degree hp
  · exact L.core_degree _ hc

theorem count_vertices (G : Graph) (hn : G.vertices.Nodup) :
    Fintype.card {v // v ∈ G.vertices} = G.vertices.length := by
  let e : {v // v ∈ G.vertices} ≃ ↥G.vertices.toFinset :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  exact (Fintype.card_congr e).trans ((Fintype.card_coe _).trans (List.toFinset_card_of_nodup hn))

theorem count_edges (G : Graph) (r f : ℕ) (hv : G.vertices.length = 2*(r+f+1))
    (hn : G.vertices.Nodup) (hh : Hubs G (f+1)) :
    G.induced.edgeFinset.card = 3*r+4*f+1 := by
  obtain ⟨u,v,ha,hu,hv',h3⟩ := hh
  let V := Finset.univ (α := {x // x ∈ G.vertices})
  have hm : u ∈ V := Finset.mem_univ _
  have hw : v ∈ V.erase u := Finset.mem_erase.mpr ⟨ha.ne.symm,Finset.mem_univ _⟩
  have hc : V.card = 2*(r+f+1) := (Finset.card_univ.trans (count_vertices G hn)).trans hv
  have hs : ∑ x ∈ (V.erase u).erase v, G.induced.degree x = ((V.erase u).erase v).card * 3 :=
    Finset.sum_const_nat (fun x hx =>
      h3 x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1)
  rw [Finset.card_erase_of_mem hw,Finset.card_erase_of_mem hm,hc] at hs
  have hd := G.induced.sum_degrees_eq_twice_card_edges
  rw [←Finset.sum_erase_add V _ hm,←Finset.sum_erase_add _ _ hw,hu,hv',hs] at hd
  omega

variable (M : Networks) (z : Known)
def outputGraph := ((family M).input z).M.doubled

theorem degrees : Hubs (outputGraph M z) (f M z+1) :=
  hubs_of_layout (wires M z).layout _ (degree_eq M z (coupled M z))

theorem counts : (outputGraph M z).vertices.length = 2 * (r M z + f M z + 1) ∧
    (outputGraph M z).vertices.Nodup ∧
    (outputGraph M z).induced.edgeFinset.card = 3*r M z+4*f M z+1 := by
  obtain ⟨hv,hn⟩ := doubled_order M z (coupled M z)
  exact ⟨hv,hn,count_edges _ _ _ hv hn (degrees M z)⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.counts
#print axioms SmithOdd.Short.Geometry.degrees
