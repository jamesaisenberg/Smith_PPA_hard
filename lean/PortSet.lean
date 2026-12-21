import OpenCore

/-! The two ends at R are distinct. Endpoint names are core labels except
for the extra end 1. Only after pairing do we give each end a fresh odd
vertex, avoiding the hub and every even core label. -/
namespace SmithOdd.Short.Geometry.Frame
open Cslib.Complexity Hub Network
variable (F : Frame)

def ends := 1 :: F.first :: F.B.free.filter (fun x => !(F.tipList.contains x))
def atCore (x : ℕ) := if x = 1 then F.last else x

theorem mem_ends (x : ℕ) : x ∈ F.ends ↔
    x = 1 ∨ x = F.first ∨ (x ∈ F.B.free ∧ ¬ F.Tip x) := by
  simp [ends,mem_tip]

theorem one_out : 1 ∉ F.B.core.vertices := by
  intro h; have := F.B.even_label h; omega

theorem ends_core {x : ℕ} (h : x ∈ F.ends) : F.atCore x ∈ F.core.vertices := by
  unfold atCore
  split
  · exact F.last_mem
  · rcases (F.mem_ends _).mp h with h|rfl|h
    · contradiction
    · exact F.first_mem
    · exact F.B.free_core h.1

theorem nd : F.ends.Nodup := by
  have ho := F.one_out
  simp only [ends,List.nodup_cons,List.mem_cons,List.mem_filter]
  exact ⟨fun h => h.elim (fun e => ho (e.symm ▸ F.first_mem))
    (fun h => ho (F.B.free_core h.1)),fun h => F.first_busy h.1,
    F.S.free_nd.filter _⟩

theorem normal {x : ℕ} (hx : x ∈ F.B.core.vertices) : F.atCore x = x :=
  ite_eq_right (fun h : x = 1 => F.one_out (h ▸ hx))

theorem fiber {x : ℕ} (hx : x ∈ F.B.core.vertices) :
    F.ends.toFinset.filter (fun z => F.atCore z = x) =
      (if x = F.last then {1} else ∅) ∪ (if x ∈ F.ends then {x} else ∅) := by
  have hn : x ≠ 1 := fun h => F.one_out (h ▸ hx)
  ext y
  rw [Finset.mem_filter,List.mem_toFinset,Finset.mem_union]
  have ho : 1 ∈ F.ends := List.mem_cons_self
  simp only [atCore]
  split_ifs <;> simp only [Finset.mem_singleton,Finset.notMem_empty] <;> grind

theorem fiber_count {x : ℕ} (hx : x ∈ F.B.core.vertices) :
    (F.ends.toFinset.filter (fun z => F.atCore z = x)).card =
      (if x = F.last then 1 else 0) + (if x ∈ F.ends then 1 else 0) := by
  rw [F.fiber hx]
  have hn : 1 ≠ x := fun h => F.one_out (h.symm ▸ hx)
  split_ifs <;> simp [hn]

theorem endNeigh (x : ℕ) (h : x = F.first ∨ x = F.last) :
    (neighborhood F.core x).card + 1 = (neighborhood F.B.core x).card := by
  have he : ¬ F.Tip x := by
    rcases h with rfl|rfl
    · exact F.root_clear (F.B.zero_lt F.B.root)
    · exact F.root_clear F.end_lt
  have hc (y : ℕ) : ¬ F.Chord x y := by
    rintro ⟨i,hi,⟨hx,_⟩|⟨_,hx⟩⟩
    · exact he ⟨i,hi,.inl hx⟩
    · exact he ⟨i,hi,.inr hx⟩
  have hn := F.ends_ne
  rcases h with rfl|rfl
  · have hf : neighborhood F.core F.first = (neighborhood F.B.core F.first).erase F.last := by
      ext y
      rw [F.neigh,F.adj,Finset.mem_erase,F.B.neigh]
      simp [Seam,hn,hc,and_comm]
    rw [hf,Finset.card_erase_add_one (F.B.neigh.mpr F.seam.symm)]
  · have hf : neighborhood F.core F.last = (neighborhood F.B.core F.last).erase F.first := by
      ext y
      rw [F.neigh,F.adj,Finset.mem_erase,F.B.neigh]
      simp [Seam,Ne.symm hn,hc,and_comm]
    rw [hf,Finset.card_erase_add_one (F.B.neigh.mpr F.seam)]

theorem chord_left {i : ℕ} (hi : i ∈ F.B.children) (y : ℕ) :
    F.Chord (F.B.pos i 11) y ↔ y = F.B.pos i 17 := by
  constructor
  · rintro ⟨j,hj,⟨he,rfl⟩|⟨rfl,he⟩⟩
    · rw [((F.B.pos_eq (F.B.child hi) (F.lt11 hi) (F.B.child hj) (F.lt11 hj)).mp he).1]
    · have := ((F.B.pos_eq (F.B.child hi) (F.lt11 hi) (F.B.child hj) (F.lt17 hj)).mp he).2
      contradiction
  · rintro rfl; exact ⟨i,hi,.inl ⟨rfl,rfl⟩⟩

theorem chord_right {i : ℕ} (hi : i ∈ F.B.children) (y : ℕ) :
    F.Chord (F.B.pos i 17) y ↔ y = F.B.pos i 11 := by
  constructor
  · rintro ⟨j,hj,⟨he,rfl⟩|⟨rfl,he⟩⟩
    · have := ((F.B.pos_eq (F.B.child hi) (F.lt17 hi) (F.B.child hj) (F.lt11 hj)).mp he).2
      contradiction
    · rw [((F.B.pos_eq (F.B.child hi) (F.lt17 hi) (F.B.child hj) (F.lt17 hj)).mp he).1]
  · rintro rfl; exact ⟨i,hi,.inr ⟨rfl,rfl⟩⟩

theorem tipNeigh {x : ℕ} (h : F.Tip x) :
    (neighborhood F.core x).card = (neighborhood F.B.core x).card + 1 := by
  have hs (y) : ¬F.Seam x y := by
    rintro (⟨rfl,_⟩|⟨_,rfl⟩)
    · exact F.root_clear F.end_lt h
    · exact F.root_clear (F.B.zero_lt F.B.root) h
  obtain ⟨i,hi,rfl|rfl⟩ := h
  · have he : neighborhood F.core (F.B.pos i 11) =
        insert (F.B.pos i 17) (neighborhood F.B.core (F.B.pos i 11)) := by
      ext y
      simp [F.neigh,F.adj,hs,F.chord_left hi,F.B.neigh,or_comm]
    rw [he,Finset.card_insert_of_notMem (mt F.B.neigh.mp (F.no_chord hi))]
  · have he : neighborhood F.core (F.B.pos i 17) =
        insert (F.B.pos i 11) (neighborhood F.B.core (F.B.pos i 17)) := by
      ext y
      simp [F.neigh,F.adj,hs,F.chord_right hi,F.B.neigh,or_comm]
    rw [he,Finset.card_insert_of_notMem (fun h => F.no_chord hi (F.B.neigh.mp h).symm)]

theorem ordinary {x : ℕ} (hf : x ≠ F.first) (hl : x ≠ F.last) (ht : ¬ F.Tip x) :
    neighborhood F.core x = neighborhood F.B.core x := by
  ext y
  rw [F.neigh,F.adj,F.B.neigh]
  have hc : ¬ F.Chord x y := by
    rintro ⟨i,hi,⟨hx,_⟩|⟨_,hx⟩⟩
    · exact ht ⟨i,hi,.inl hx⟩
    · exact ht ⟨i,hi,.inr hx⟩
  simp [hc,Seam,hf,hl]

theorem cubic {x : ℕ} (hx : x ∈ F.B.core.vertices) :
    (neighborhood F.core x).card +
      (F.ends.toFinset.filter (fun z => F.atCore z = x)).card +
      (if x = 0 then 1 else 0) = 3 := by
  classical
  rw [F.fiber_count hx]
  simp only [F.mem_ends]
  have h1 : x ≠ 1 := fun h => F.one_out (h ▸ hx)
  by_cases hf : x = F.first
  · subst x
    have he := F.endNeigh _ (.inl rfl)
    have ht : (neighborhood F.B.core F.first).card = 3 :=
      F.B.busy_degree F.B.root (F.B.zero_lt F.B.root) F.first_busy
    simp [F.ends_ne,show F.first ≠ 0 from F.B.pos_ne 0 0]; omega
  by_cases hl : x = F.last
  · subst x
    have he := F.endNeigh _ (.inr rfl)
    have ht : (neighborhood F.B.core F.last).card = 2 :=
      F.B.free_degree F.B.root F.end_lt F.last_free
    have hc : ¬F.Tip F.last := F.root_clear F.end_lt
    simp [F.last_free,hc,show F.last ≠ 0 from F.B.pos_ne 0 F.endSlot]; omega
  by_cases ht : F.Tip x
  · rw [F.tipNeigh ht]
    have ha := F.is_free ht
    have h0 : x ≠ 0 := by rintro rfl; obtain ⟨i,_,h|h⟩ := ht <;> exact F.B.pos_ne _ _ h.symm
    simp only [h1,hf,hl,h0,ht,not_true_eq_false,and_false,or_self,ite_false]
    obtain rfl|⟨i,hi,k,hk,rfl⟩ := (F.B.mem_core _).mp hx
    · contradiction
    rw [F.B.free_degree hi hk ha]
  · rw [F.ordinary hf hl ht]
    simp only [h1,hf,hl,ht,not_false_eq_true,and_true,false_or,ite_false]
    obtain rfl|⟨i,hi,k,hk,rfl⟩ := (F.B.mem_core _).mp hx
    · simp [F.B.zero_degree]
    · by_cases h : F.B.pos i k ∈ F.B.free
      · simp [h,F.B.free_degree hi hk h]
      · simp [h,F.B.busy_degree hi hk h]

end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.cubic
