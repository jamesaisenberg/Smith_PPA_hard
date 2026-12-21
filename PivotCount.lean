module

public import Rotation

@[expose] public section

/-! The parity calculation and the involution within a path. -/
namespace SmithOdd.Rotate
open Cslib.Complexity Hub
variable {x : Instance} {p : List ℕ} {i : ℕ}

theorem entry {j : ℕ} (hj : j < p.length) : p.getD j 0 ∈ p := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem inject (hp : Path x p) {a b : ℕ} (ha : a < p.length) (hb : b < p.length) :
    p.getD a 0 = p.getD b 0 ↔ a = b := by
  rw [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb,hp.nodup.getElem_inj_iff]

theorem distinct (x : Instance) (p : List ℕ) : (pivots x p).Nodup :=
  List.nodup_range.filter _

theorem parity (hp : Path x p) : (pivots x p).length % 2 = 1 ↔ closes x p := by
  have h := hp.len
  let A := neighborhood (G x) (last p)
  let u := p.getD (p.length-2) 0
  let v := p.getD 0 0
  have hv : v ∈ p := entry (by omega)
  have hu : u ∈ A := by
    refine mem_neighborhood.mpr ⟨(hp.mem _).mp (entry (by omega)),?_⟩
    have he := hp.chain.getElem (p.length-2) (by omega)
    unfold last u
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    convert he.symm using 2
    grind
  have huv : v ≠ u := fun e => by
    have hi := (inject hp (a:=0) (b:=p.length-2) (by omega) (by omega)).mp e
    omega
  have ho : Odd A.card := by
    rw [show A.card = _ from neighborhood_degree (G x) (x:=last p)
      ((hp.mem _).mp (entry (by omega)))]
    exact x.property.1 _
  let B := (A.erase u).erase v
  have hb : (pivots x p).length = B.card := by
    rw [← List.toFinset_card_of_nodup (distinct x p)]
    refine Finset.card_bij (fun i _ => p.getD i 0) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi,hl,ha⟩ := pivot_iff.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_erase.mpr ⟨fun e => by have := (inject hp (a:=i) (b:=0) (by omega) (by omega)).mp e;omega,
        Finset.mem_erase.mpr ⟨fun e => by have := (inject hp (a:=i) (b:=p.length-2) (by omega) (by omega)).mp e;omega,
          mem_neighborhood.mpr ⟨(hp.mem _).mp (entry (by omega)),ha⟩⟩⟩
    · intro a ha b hb he
      have h1 := (pivot_iff.mp (List.mem_toFinset.mp ha)).2.1
      have h2 := (pivot_iff.mp (List.mem_toFinset.mp hb)).2.1
      exact (inject hp (by omega) (by omega)).mp he
    · intro y hy
      obtain ⟨hv',hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨hu',hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨hm,ha⟩ := mem_neighborhood.mp hy
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((hp.mem _).mpr hm)
      have hj' : p.getD j 0 = p[j] := List.getD_eq_getElem _ _ hj
      have hne : p[j] ≠ last p := ha.ne.symm
      have hs : j ≠ 0 := fun e => hv' (hj'.symm.trans (congrArg (fun r => p.getD r 0) e))
      have he : j ≠ p.length-2 := fun e => hu' (hj'.symm.trans (congrArg (fun r => p.getD r 0) e))
      have ht : j ≠ p.length-1 := fun e => hne (hj'.symm.trans (congrArg (fun r => p.getD r 0) e))
      exact ⟨j,List.mem_toFinset.mpr (pivot_iff.mpr ⟨by omega,by omega,by rw [hj'];exact ha⟩),hj'⟩
  have hc : v ∈ A.erase u ↔ closes x p := by
    rw [Finset.mem_erase,mem_neighborhood]
    exact ⟨fun t => t.2.2,fun e => ⟨huv,(hp.mem _).mp hv,e⟩⟩
  obtain ⟨m,hm⟩ := ho
  rw [hb,← hc]
  unfold B
  have ha := Finset.card_erase_of_mem hu
  by_cases he : v ∈ A.erase u
  · rw [Finset.card_erase_of_mem he]
    have := Finset.card_pos.mpr ⟨_,he⟩
    exact iff_of_true (by omega) he
  · rw [Finset.erase_eq_of_notMem he]
    exact iff_of_false (by omega) he

def mate (l : List ℕ) (i : ℕ) := l.getD (l.length-1-l.idxOf i) 0
def center (l : List ℕ) := l.getD (l.length/2) 0

theorem mate_mem {l : List ℕ} (hi : i ∈ l) : mate l i ∈ l := by
  have := List.idxOf_lt_length_iff.mpr hi
  exact entry (by omega)

theorem mate_mate {l : List ℕ} (hn : l.Nodup) (hi : i ∈ l) : mate l (mate l i) = i := by
  have h := List.idxOf_lt_length_iff.mpr hi
  have hs : l.length-1-l.idxOf i < l.length := by omega
  unfold mate
  rw [List.getD_eq_getElem _ _ hs,hn.idxOf_getElem,
    show l.length-1-(l.length-1-l.idxOf i) = l.idxOf i by omega,
    List.getD_eq_getElem _ _ h,List.getElem_idxOf]

theorem center_spec {l : List ℕ} (hn : l.Nodup) (ho : l.length % 2 = 1) :
    center l ∈ l ∧ mate l (center l) = center l := by
  have hs : l.length/2 < l.length := by omega
  refine ⟨entry hs,?_⟩
  unfold mate center
  rw [List.getD_eq_getElem _ _ hs,hn.idxOf_getElem,
    show l.length-1-l.length/2 = l.length/2 by omega,List.getD_eq_getElem _ _ hs]

theorem fixed_mate {l : List ℕ} (hn : l.Nodup) (hi : i ∈ l) (he : mate l i = i) :
    l.length % 2 = 1 ∧ center l = i := by
  have h := List.idxOf_lt_length_iff.mpr hi
  have hs : l.length-1-l.idxOf i < l.length := by omega
  unfold mate at he
  rw [List.getD_eq_getElem _ _ hs] at he
  have ht := hn.idxOf_getElem _ hs
  rw [he] at ht
  refine ⟨by omega,?_⟩
  rw [center,show l.length/2 = l.idxOf i by omega,List.getD_eq_getElem _ _ h,List.getElem_idxOf]
end SmithOdd.Rotate
