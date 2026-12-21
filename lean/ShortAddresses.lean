import ShortOccupancy

/-! The allocation table is a precise inventory of every intermediate
occupancy. No slot can be used twice and every selector visit has a unique
allocated physical block with the input literals carried by that visit. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits
open Pairing.Net (Gate names)

def nodes (H : State) := H.map Prod.fst
def labels (H : State) := (nodes H).map Prod.fst
def active (H : State) : Visits.Bank :=
  H.filterMap (fun c => c.2.map (fun d => (c.1.2,d)))

variable {H J K : State} {p : List Job} {n : Node} {s : Option Bool}

theorem nodes_add (H J : State) : nodes (H+J) = nodes H + nodes J := Multiset.map_add ..
theorem nodes_row (n : Node) (s : Option Bool) : nodes (row n s) = {n} := rfl

theorem nodes_bank (b : Gate → Node) (s : Option Bool) (Q : List Gate) :
    nodes (bank b s Q) = ↑(Q.map b) := by
  simp only [nodes,bank,Multiset.map_coe,List.map_map]; rfl

theorem Exec.preserve (h : Exec H p J) : nodes H = nodes J := by
  induction h with
  | append _ _ h₁ h₂ => exact h₁.trans h₂
  | frame _ _ ih => rw [nodes_add,nodes_add,ih]
  | _ => rfl

theorem Exec.split (h : Exec H p J) (k : ℕ) :
    ∃ K, Exec H (p.take k) K ∧ Exec K (p.drop k) J := by
  induction h generalizing k with
  | nil => simp only [List.take_nil,List.drop_nil]; exact ⟨_,.nil _,.nil _⟩
  | @append H J K p q h g ih₁ ih₂ =>
    by_cases hk : k ≤ p.length
    · obtain ⟨t,ht,hg⟩ := ih₁ k
      rw [List.take_append_of_le_length hk,List.drop_append_of_le_length hk]
      exact ⟨t,ht,hg.append g⟩
    · obtain ⟨t,ht,hg⟩ := ih₂ (k-p.length)
      rw [List.take_append,List.take_of_length_le (by omega),List.drop_append,List.drop_eq_nil_of_le (by omega : p.length ≤ k),List.nil_append]
      exact ⟨t,h.append ht,hg⟩
  | frame _ K ih =>
    obtain ⟨t,ht,hg⟩ := ih k
    exact ⟨_,ht.frame K,hg.frame K⟩
  | load n d =>
    cases k
    · exact ⟨_,.nil _,.load n d⟩
    · simp only [List.take_succ_cons,List.take_nil,List.drop_succ_cons,List.drop_nil]; exact ⟨_,.load n d,.nil _⟩
  | drop n d =>
    cases k
    · exact ⟨_,.nil _,.drop n d⟩
    · simp only [List.take_succ_cons,List.take_nil,List.drop_succ_cons,List.drop_nil]; exact ⟨_,.drop n d,.nil _⟩
  | turn n i d =>
    cases k
    · exact ⟨_,.nil _,.turn n i d⟩
    · simp only [List.take_succ_cons,List.take_nil,List.drop_succ_cons,List.drop_nil]; exact ⟨_,.turn n i d,.nil _⟩

def selector : Action → Sel
  | .route b _ => b.1
  | .center b _ _ => b

theorem Exec.mem (h : Exec H p J) {j : Job} (hj : j ∈ p) : (j.1,selector j.2) ∈ nodes H := by
  induction h with
  | nil => cases hj
  | append h _ ih₁ ih₂ =>
    rcases List.mem_append.mp hj with h₁|h₂
    · exact ih₁ h₁
    · rw [h.preserve]; exact ih₂ h₂
  | frame _ _ ih => rw [nodes_add]; exact Multiset.mem_add.mpr (.inl (ih hj))
  | load n d | drop n d | turn n _ d =>
    obtain rfl := List.mem_singleton.mp hj
    exact Multiset.mem_singleton_self n

variable (M : Networks) (z : Known)

theorem initial_table : nodes (initial M z) = ↑(table M z) := by
  have hcons (n : Node) (L : List Node) : (↑(n::L) : Multiset Node) = {n} + ↑L := by
    rw [Multiset.singleton_add]; rfl
  simp only [initial,reg,before,dormant,after,nodes_add,nodes_row,nodes_bank,
    X,Y,V,L,C,table,G,List.map_append,←Multiset.coe_add,hcons]
  ac_rfl

theorem final_table : nodes (final M z) = ↑(table M z) :=
  (occupancy M z).preserve.symm.trans (initial_table M z)

theorem all_slots (k : ℕ) :
    ∃ K, Exec (initial M z) ((program M z).take k) K ∧ Exec K ((program M z).drop k) (final M z) ∧
      nodes K = ↑(table M z) ∧ (labels K).Nodup := by
  obtain ⟨K,hk,hf⟩ := (occupancy M z).split k
  have he := hk.preserve.symm.trans (initial_table M z)
  refine ⟨K,hk,hf,he,?_⟩
  rw [labels,he,Multiset.map_coe,Multiset.coe_nodup]
  exact table_keys M z

theorem addressed (j : Job) (hj : j ∈ program M z) :
    (table M z)[addr M z j.1]? = some (j.1,selector j.2) ∧
    addr M z j.1 < 2 * Tape.size M z - 1 ∧
    (blocks M z)[addr M z j.1]? = some (selector j.2) := by
  have hm := (occupancy M z).mem hj
  rw [initial_table,Multiset.mem_coe] at hm
  have ha := addr_lookup M z _ hm
  refine ⟨ha,?_,?_⟩
  · rw [←length_blocks,←table_eq,List.length_map]
    exact List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hm) |>.trans_eq
      (List.length_map ..)
  · rw [←table_eq,List.getElem?_map,ha]; rfl

theorem active_add (H J : State) : active (H+J) = active H + active J :=
  Multiset.filterMap_add ..

theorem active_row (n : Node) (d : Bool) : active (row n (some d)) = {(n.2,d)} := rfl

theorem inactive_row (n : Node) : active (row n none) = 0 := rfl

theorem inactive_bank (b : Gate → Node) (Q : List Gate) : active (bank b none Q) = 0 := by
  induction Q with
  | nil => rfl
  | cons g Q ih => rw [bank_cons,active_add,inactive_row,ih,zero_add]

theorem writers_active (Q : List Gate) : active (bank writer on Q) = ↑(mains Q) := by
  induction Q with
  | nil => rfl
  | cons g Q ih =>
    rw [bank_cons,active_add,ih,show mains (g::Q) = (wr g,true)::mains Q from rfl,cons]
    rfl

theorem zeros_active (Q : List Gate) : active (bank blanker on Q) = ↑(Steps.zeros Q) := by
  induction Q with
  | nil => rfl
  | cons g Q ih =>
    rw [bank_cons,active_add,ih,show Steps.zeros (g::Q) = (zr g.1,true)::Steps.zeros Q from rfl,cons]
    rfl

theorem active_initial : active (initial M z) = start (cx M z) := by
  simp only [initial,reg,before,after,dormant,active_add,off,inactive_row,
    inactive_bank,show (some true) = on from rfl,writers_active,zeros_active,zero_add,add_zero]
  simp only [on,pre,active_row,X,L,start,cx,source,←Multiset.coe_add,cons]
  first | ac_rfl | simp only [add_assoc,add_comm,add_left_comm]

theorem active_final : active (final M z) = start (cc M z) := by
  simp only [final,reg,before,after,dormant,active_add,off,inactive_row,
    inactive_bank,show (some true) = on from rfl,writers_active,zeros_active,zero_add,add_zero]
  simp only [pre,active_row,C,start,cc,←Multiset.coe_add]
  ac_rfl

def indexed :=
  (program M z).map (fun j => (left M z j.1,j.2))

def framed := (indexed M z).flatMap (fun j => emit j.1 j.2)

theorem framed_length (W : Wiring) :
    (compile W (framed M z)).length = 39 * Tape.size M z + 95 * width z.val + 47 := by
  have hi : (indexed M z).map Prod.snd = script M z := by
    rw [indexed,List.map_map]
    exact erase M z
  rw [framed,Visits.compile_length,hi,length_script]

end SmithOdd.Short.Slots
#print axioms SmithOdd.Short.Slots.all_slots
#print axioms SmithOdd.Short.Slots.addressed
#print axioms SmithOdd.Short.Slots.framed_length
