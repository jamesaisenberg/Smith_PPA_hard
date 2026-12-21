import EndpointSets
/-! Exact matching inventory of the fixed wires before bridges are added. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected

variable (M : Networks) (z : Known)

theorem piece_ends {i : ℕ} (hi : i ∈ markers M z) :
    (ends (piece M z i)).Perm (pinsAt M z i ++ (frame M z).bare i) := by
  obtain ⟨hn,hl⟩ := chain_size M z hi
  have hp := (body_ends _ hl (by rw [hn]; exact (frame M z).lt17 hi)).map (rowName M z i)
  rw [List.map_append,List.map_map] at hp
  rw [piece,_root_.SmithOdd.Tape.rename_ends]
  refine hp.trans (List.Perm.append ?_ ?_)
  · exact List.Perm.of_eq (List.map_congr_left fun x hx => row_pin M z i (positive_mem.mp hx).2)
  · rw [hn,Frame.bare]
    exact List.Perm.of_eq (List.map_congr_left fun x _ => row_pos M z i x)

theorem ends_flat (I : List ℕ) (p : ℕ → Pairing.Wiring) :
    ends (I.flatMap p) = I.flatMap (fun i => ends (p i)) := List.flatMap_assoc

def bankPins := (markers M z).flatMap (pinsAt M z)

private theorem sort_ends (a b c d e f g : List ℕ) (h : (a ++ (c ++ e)).Perm (f ++ g)) :
    (a ++ (b ++ c) ++ (d ++ e)).Perm ((b ++ (f ++ d)) ++ g) := by
  simp only [List.append_assoc]
  apply (List.perm_append_comm_assoc a b _).trans
  apply List.Perm.append_left
  apply ((List.perm_append_comm_assoc c d e).append_left a).trans
  apply (List.perm_append_comm_assoc a d _).trans
  exact (h.append_left d).trans (List.perm_append_comm_assoc d f g)

theorem skeleton_ends :
    (ends (skeleton M z)).Perm (junctions M z ++ (frame M z).ends) := by
  have hp := (List.Perm.flatMap_left (markers M z) (fun i hi => piece_ends M z hi)).trans
    (List.flatMap_append_perm _ _ _).symm
  rw [skeleton,ends_append,ends_flat]
  apply ((loom_ends M z).append hp).trans
  let F := frame M z
  change ([0,1] ++ (contacts M z ++ F.line) ++ (bankPins M z ++ F.B.children.flatMap F.bare)).Perm
    ((contacts M z ++ (F.sockets ++ bankPins M z)) ++ F.ends)
  have ho : ([0,1] ++ (F.line ++ F.B.children.flatMap F.bare)).Perm (F.sockets ++ F.ends) := by
    rw [List.cons_append,List.cons_append,List.nil_append]
    exact F.split_outside
  exact sort_ends [0,1] (contacts M z) F.line (bankPins M z) (F.B.children.flatMap F.bare)
    F.sockets F.ends ho

theorem bank_mem (x : ℕ) : x ∈ bankPins M z ↔
    ∃ i ∈ markers M z, ∃ k ∈ positive (chain M z i).ring.r, terminal i k = x := by
  simp [bankPins,pinsAt]

theorem bank_nd : (bankPins M z).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ =>
    List.nodup_range.tail.map (fun _ _ he => (terminal_inj he).2),?_⟩
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (markers_nd M z))
  intro i j _ _ h
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,he⟩ := List.mem_map.mp hy
  exact h (terminal_inj he).1.symm

theorem outer_parity {x : ℕ} (hx : x ∈ (frame M z).sockets ++ (frame M z).ends) :
    x = 1 ∨ x%2 = 0 := by
  let F := frame M z
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact .inr (F.B.even_label (F.B.pos_mem F.B.root (F.B.bound _ hi)))
  rcases (F.mem_ends x).mp h with hh|rfl|hh
  · exact .inl hh
  · exact .inr (F.B.even_label F.first_mem)
  · exact .inr (F.B.even_label (F.B.free_core hh.1))

theorem full_nd : (junctions M z ++ (frame M z).ends).Nodup := by
  let F := frame M z
  change (contacts M z ++ (F.sockets ++ bankPins M z) ++ F.ends).Nodup
  rw [List.append_assoc,List.append_assoc,
    ((List.perm_append_comm_assoc F.sockets (bankPins M z) F.ends).append_left (contacts M z)).nodup_iff]
  have ho := F.split_outside.nodup F.outside_nd
  have hb : (bankPins M z ++ (F.sockets ++ F.ends)).Nodup := by
    refine List.nodup_append.mpr ⟨bank_nd M z,ho,?_⟩
    intro x hx y hy
    obtain ⟨i,_,k,_,rfl⟩ := (bank_mem M z x).mp hx
    have := outer_parity M z hy
    unfold terminal
    omega
  refine List.nodup_append.mpr ⟨List.nodup_range.map contact_inj,hb,?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hy with h|h
  · obtain ⟨_,_,_,_,rfl⟩ := (bank_mem M z y).mp h
    unfold contact terminal; omega
  · have := outer_parity M z h
    unfold contact; omega

theorem skeleton_nd : (ends (skeleton M z)).Nodup :=
  (skeleton_ends M z).symm.nodup (full_nd M z)

theorem cover {D : Pairing.Wiring} (hd : (ends D).Perm (junctions M z)) :
    Pairing.Layout (frame M z).ends (skeleton M z) D :=
  ⟨skeleton_nd M z,(skeleton_ends M z).trans (hd.symm.append_right _)⟩

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.cover
