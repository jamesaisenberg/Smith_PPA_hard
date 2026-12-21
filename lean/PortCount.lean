import PhaseIO
import HubPromise

/-! Actual cardinalities of vertex and port lists in the expanded graph
and degrees of the two exceptional vertices after the splice. -/
namespace SmithOdd.Short.Geometry
open Hub Cslib.Complexity Undirected

namespace Frame
variable (F : Frame)

theorem tip_nd : F.tipList.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i hi => by simp [F.chord_ne hi],?_⟩
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp F.S.nodup)
  intro i j hi hj hn
  have hh := F.B.child hi
  have hg := F.B.child hj
  apply List.disjoint_left.mpr
  intro x hx hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with he|he
  · exact hn ((F.B.pos_eq hh (F.lt11 hi) hg (F.lt11 hj)).mp he).1
  · exact hn ((F.B.pos_eq hh (F.lt11 hi) hg (F.lt17 hj)).mp he).1
  · exact hn ((F.B.pos_eq hh (F.lt17 hi) hg (F.lt11 hj)).mp he).1
  · exact hn ((F.B.pos_eq hh (F.lt17 hi) hg (F.lt17 hj)).mp he).1

theorem free_count :
    F.B.free.length + 2 * F.B.children.length = F.B.positions.length := by
  let p := fun d : ℕ × ℕ => decide (d.2 ≠ 0) && !(decide (d.1 = 0) && F.B.children.contains d.2)
  have hn : F.B.children.Nodup := F.S.nodup
  have h0 : 0 ∉ F.B.children := fun h => F.B.child_ne h rfl
  have he : ((F.B.positions.filter fun d => !(p d))).Perm
      (F.B.rings.map (fun i => (i,0)) ++ F.B.children.map (fun k => (0,k))) := by
    apply (List.perm_ext_iff_of_nodup ((Board.positions_nd hn).filter _) _).mpr
    · rintro ⟨i,k⟩
      simp only [List.mem_filter,Board.mem_positions,p,
        List.mem_append,List.mem_map,Prod.mk.injEq]
      have hp (j) (hj : j ∈ F.B.rings) := F.B.zero_lt hj
      have hq (j) (hj : j ∈ F.B.children) := F.B.bound j hj
      have := F.B.root
      grind
    · refine List.nodup_append.mpr ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1)
        (List.nodup_cons.mpr ⟨h0,hn⟩),List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hn,?_⟩
      rintro x hx _ hy rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,h⟩ := List.mem_map.mp hy
      exact h0 ((Prod.mk.inj h).2 ▸ hj)
  have hl := (List.filter_append_perm p F.B.positions).length_eq
  rw [List.length_append,he.length_eq,List.length_append,List.length_map,List.length_map,
    Board.rings,List.length_cons] at hl
  change (0 :: ((F.B.positions.filter p).map F.B.point)).length + _ = _
  rw [List.length_cons,List.length_map]; omega

theorem ends_count :
    F.ends.length + 4 * F.B.children.length = F.B.core.vertices.length + 1 := by
  have he : (F.B.free.filter (fun x => F.tipList.contains x)).Perm F.tipList := by
    apply (List.perm_ext_iff_of_nodup (F.S.free_nd.filter _) F.tip_nd).mpr
    intro x
    simp only [List.mem_filter,List.contains_iff_mem,F.mem_tip]
    exact and_iff_right_of_imp F.is_free
  have hw := (List.filter_append_perm (fun x => F.tipList.contains x) F.B.free).length_eq
  rw [List.length_append,he.length_eq] at hw
  have ht : F.tipList.length = 2*F.B.children.length := by
    simp [tipList,List.length_flatMap,List.map_const',Nat.mul_comm]
  have hf := F.free_count
  simp only [ends,Board.core,List.length_cons,List.length_map]
  omega

theorem vertices_nd : F.core.vertices.Nodup := by
  refine List.nodup_cons.mpr ⟨?_,List.Nodup.map_on (fun _ hx _ hy => Board.point_inj hx hy)
    (Board.positions_nd F.S.nodup)⟩
  rintro h
  obtain ⟨⟨i,k⟩,_,he⟩ := List.mem_map.mp h
  exact F.B.pos_ne i k he

theorem half_nd (A : F.PairedEnds) : A.wiring.expanded.vertices.Nodup := by
  refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨F.vertices_nd,F.nd.map injective,?_⟩⟩
  · rw [List.mem_append]
    exact not_or.mpr ⟨A.wiring.fresh,A.wiring.hub_free⟩
  · rintro i hi _ hp rfl; exact A.wiring.outside _ hp hi

end Frame

variable (M : Networks) (z : Known) (A : (frame M z).PairedEnds)

theorem core_order : (frame M z).core.vertices.length = r M z := by
  change (0 :: ((board M z).positions.map (board M z).point)).length = _
  rw [List.length_cons,List.length_map]
  exact slots_eq M z

theorem port_order : (frame M z).ends.length = f M z := by
  have h := (frame M z).ends_count
  have hc : (frame M z).B.children.length = Tape.size M z := by
    change (markers M z).length = _
    simp [markers]
  have hr : (frame M z).B.core.vertices.length = r M z := core_order M z
  rw [hc,hr] at h
  unfold f; omega

theorem half_order : A.wiring.expanded.vertices.length = r M z + f M z + 1 := by
  change (1 :: ((frame M z).core.vertices ++ (frame M z).ports)).length = _
  rw [List.length_cons,List.length_append,Frame.ports,List.length_map,core_order,port_order]

theorem degree_eq : (neighborhood A.wiring.expanded 1).card = f M z + 1 :=
  A.hub_degree.trans (congrArg (·+1) (port_order M z))

theorem degree_lower : 108 * Tape.size M z ≤ (neighborhood A.wiring.expanded 1).card := by
  rw [degree_eq]; exact (size_bounds M z).1

theorem two_hubs : TwoHubs.Shape A.wiring.marked.doubled := TwoHubs.shape A.wiring.layout

theorem doubled_order :
    A.wiring.marked.doubled.vertices.length = 2 * (r M z + f M z + 1) ∧
    A.wiring.marked.doubled.vertices.Nodup := by
  have hn := (frame M z).half_nd A
  change ((A.wiring.expanded.vertices.map (Double.tag false) ++
    A.wiring.expanded.vertices.map (Double.tag true)).length = _) ∧ _
  constructor
  · rw [List.length_append,List.length_map,List.length_map,half_order,two_mul]
  · refine List.nodup_append.mpr ⟨hn.map (fun _ _ h => (Double.tag_eq.mp h).2),
      hn.map (fun _ _ h => (Double.tag_eq.mp h).2),?_⟩
    rintro x hx y hy h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true (Double.tag_eq.mp h).1

theorem hub_pair (i : Bool) :
    let G := A.wiring.marked
    G.doubled.induced.degree ⟨Double.tag i G.u,(G.tag_mem i G.u).mpr G.hu⟩ = f M z + 1 := by
  let G := A.wiring.marked
  exact (G.degree_tag G.hu i).trans ((neighborhood_degree _ G.hu).symm.trans (degree_eq M z A))

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.half_order
#print axioms SmithOdd.Short.Geometry.degree_lower
#print axioms SmithOdd.Short.Geometry.two_hubs
