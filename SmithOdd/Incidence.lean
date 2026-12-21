module
public import SmithOdd.Raw

/-! The free legs and the parent links give one incidence at every
ring slot, and two at the auxiliary entry. The junction contacts also
have two incidences when the bridging wires are included. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing

namespace Board
variable (B : Board)

def taps := B.rings.map B.link
def slots := B.positions.map B.point

theorem core_nd (hd : B.children.Nodup) : B.core.vertices.Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,_,he⟩ := List.mem_map.mp h
    exact B.pos_ne i k he
  · exact List.Nodup.map_on (fun _ hx _ hy => point_inj hx hy) (positions_nd hd)

theorem tap_mem (x : ℕ) :
    x ∈ ends B.taps ↔ ∃ i ∈ B.rings, x = B.parent i ∨ x = B.pos i 0 := by
  simp only [ends,taps,List.flatMap_map,List.mem_flatMap,link,List.mem_cons,List.not_mem_nil,
    or_false]

theorem tap_nd (hd : B.children.Nodup) : (ends B.taps).Nodup := by
  have hr : B.rings.Nodup := List.nodup_cons.mpr ⟨fun hc => B.child_ne hc rfl,hd⟩
  simp only [taps,ends,List.flatMap_map,link]
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    simp [(B.parent_out hi (B.zero_lt hi)).symm]
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hr)
    intro i j hi hj hij
    have hij' : B.parent i ≠ B.parent j := by
      rcases B.mem_rings.mp hi with rfl|hi <;> rcases B.mem_rings.mp hj with rfl|hj
      · contradiction
      · simp [parent,B.child_ne hj,Ne.symm (B.pos_ne 0 j)]
      · simp [parent,B.child_ne hi]
      · simp [parent,B.child_ne hi,B.child_ne hj,B.pos_eq B.root (B.bound _ hi) B.root
          (B.bound _ hj),hij]
    have hz : 0 ∉ B.children := fun hc => B.child_ne hc rfl
    have h1 := B.parent_ne hi (B.zero_lt hi) hj
    have h2 := B.parent_ne hj (B.zero_lt hj) hi
    have h3 := B.pos_eq hi (B.zero_lt hi) hj (B.zero_lt hj)
    intro x hx hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    grind

theorem taps_cover (hd : B.children.Nodup) :
    (B.free ++ ends B.taps).Perm (0 :: B.core.vertices) := by
  let l := B.free.tail
  have eq : B.free = 0 :: l := rfl
  have eqm (x : ℕ) : x ∈ l ↔ x ∈ B.free ∧ x ≠ 0 := by
    have hz := (List.nodup_cons.mp (show (0 :: l).Nodup from free_nd hd)).1
    rw [eq,List.mem_cons]
    grind
  have disj : ∀ a ∈ l, ∀ b ∈ ends B.taps, a ≠ b := by
    intro x hx y hy he
    subst y
    obtain ⟨hm,hn⟩ := (eqm x).mp hx
    obtain ⟨i,hi,h|h⟩ := (B.tap_mem _).mp hy
    · subst x
      rcases B.mem_rings.mp hi with rfl|hc
      · exact hn rfl
      · rw [parent,ite_eq_right (B.child_ne hc)] at hm
        exact ((B.pos_free B.root (B.bound _ hc)).mp hm).2 ⟨rfl,hc⟩
    · subst x
      exact ((B.pos_free hi (B.zero_lt hi)).mp hm).1 rfl
  rw [eq,List.cons_append]
  apply List.Perm.cons
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨(free_nd hd).tail,B.tap_nd hd,disj⟩) (B.core_nd hd)).mpr
  intro x
  rw [List.mem_append,eqm,B.tap_mem]
  constructor
  · rintro (⟨hx,_⟩|⟨i,hi,rfl|rfl⟩)
    · exact B.free_core hx
    · exact B.parent_mem hi
    · exact B.pos_mem hi (B.zero_lt hi)
  · intro hx
    rcases (B.mem_core _).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
    · exact .inr ⟨0,B.root,.inl rfl⟩
    by_cases hz : k = 0
    · subst k; exact .inr ⟨i,hi,.inr rfl⟩
    by_cases hb : i = 0 ∧ k ∈ B.children
    · obtain ⟨rfl,hc⟩ := hb
      exact .inr ⟨k,B.child hc,.inl (by simp [parent,B.child_ne hc])⟩
    · exact .inl ⟨(B.pos_free hi hk).mpr ⟨hz,hb⟩,B.pos_ne i k⟩

end Board
namespace Raw
variable (R : Raw)

def contacts := ends R.bridges ++ R.B.core.vertices
def fixed := R.wires ++ R.bridges ++ R.B.taps

theorem contacts_nd : R.contacts.Nodup :=
  List.nodup_append.mpr ⟨(List.nodup_append.mp (R.layout.cover.nodup_iff.mp R.layout.distinct)).1,
    R.B.core_nd R.shape.nodup,fun i hi _ hj e => R.fresh i hi (e ▸ hj)⟩

theorem contact_mem (i : ℕ) :
    i ∈ R.contacts ↔ i ∈ R.B.core.vertices ++ ends (R.wires ++ R.bridges) := by
  simp only [contacts,ends_append,List.mem_append,R.layout.cover.mem_iff]
  have hf := @R.B.free_core i
  tauto

theorem fixed_ends : (ends R.fixed ++ R.B.slots).Perm (R.contacts ++ R.contacts) := by
  have hw := Multiset.coe_eq_coe.mpr R.layout.cover
  have ht := Multiset.coe_eq_coe.mpr (R.B.taps_cover R.shape.nodup)
  have h0 : ((R.B.core.vertices : List ℕ) : Multiset ℕ) = {0} + (R.B.slots : Multiset ℕ) := rfl
  change _ = ({0} : Multiset ℕ) + (R.B.core.vertices : Multiset ℕ) at ht
  rw [← Multiset.coe_eq_coe]
  simp only [fixed,contacts,ends_append,← Multiset.coe_add] at hw ht ⊢
  rw [hw,add_right_comm _ (ends R.bridges : Multiset ℕ),add_assoc (ends R.bridges : Multiset ℕ),
      ht,h0]
  ac_rfl

theorem fixed_iff {f : Color ℕ} : Respects R.fixed f ↔
    Respects (R.wires ++ R.bridges) f ∧ ∀ i ∈ R.B.rings, f (R.B.parent i) = f (R.B.pos i 0) := by
  rw [fixed,respects_append]
  apply and_congr_right
  intro _
  constructor
  · exact fun h i hi => h _ (List.mem_map_of_mem hi)
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact h i hi

end Raw

end SmithOdd.Hub
