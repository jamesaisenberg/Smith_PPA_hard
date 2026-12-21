module

public import SplitLine

@[expose] public section
/-! Colors at block boundaries in the order of traversal.
The right boundary of the active block stands for redirected label 1. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape
variable {M : Networks} {z : Known} {i : ℕ} {h C w : Color ℕ}

structure Edges (M : Networks) (z : Known) (i : ℕ) (h C w : Color ℕ) : Prop where
  begin : C (offset M z i) = w 31
  turn : C (offset M z i+26) = C 2
  finish : C (Slots.span M z-2) = w 0
  rest : ∀ j ∈ keys M z, j ≠ owner M z i → Band M z i h C j

theorem boundaries (hi : i ∈ ids M z) (hf : Flow (w 31) (stream (offset M z i) h (others M z i)) (w 0)) :
    ∃ C, Edges M z i h C w := by
  obtain ⟨P,Q,he⟩ := List.mem_iff_append.mp (show owner M z i ∈ keys M z from owner_domain M z hi)
  obtain ⟨ho,hp,hq⟩ := division he
  rw [ho,stream_app] at hf
  obtain ⟨a,ha,hb⟩ := hf.split stream_len
  obtain ⟨B,h1,h2,h3⟩ := banding (P := []) (Q := P) (R := owner M z i :: Q)
    (by exact he) (backward hp ha)
  obtain ⟨D,h4,h5,h6⟩ := banding (P := P++[owner M z i]) (Q := Q) (R := [])
    (by simp [he]) (forward hq hb)
  have hl : (keys M z).length = (Slots.table M z).length := List.length_map ..
  rw [he,List.length_append,List.length_cons] at hl
  have hd : (P ++ owner M z i :: Q).Nodup := he ▸ (show (keys M z).Nodup from Slots.table_keys M z)
  have hx : offset M z i = 2+26*P.length := by
    change 2+26*(keys M z).idxOf (owner M z i) = _
    rw [he,List.idxOf_append_of_notMem (fun h => (List.nodup_append.mp hd).2.2 _ h _
      List.mem_cons_self rfl)]
    simp
  simp only [List.length_nil,List.length_append,List.length_singleton,Nat.zero_add,
    Nat.mul_zero,Nat.add_zero] at h1 h2 h4 h5
  let x := offset M z i
  let C : Color ℕ := fun k => if k ≤ x then B k else D k
  have h2x : 2 ≤ x := Slots.left_pos M z _
  change x = _ at hx
  refine ⟨C,?_,?_,?_,?_⟩
  · change C x = _
    simp [C,hx,h2]
  · change C (x+26) = C 2
    rw [show C (x+26) = D (x+26) from ite_eq_right (by omega),
        show C 2 = B 2 from ite_eq_left h2x,h1,show x+26 = 2+26*(P.length+1) by omega,h4]
  · have hg : Slots.span M z - 2 = 2+26*(P.length+1+Q.length) := by unfold Slots.span; omega
    rw [hg]
    exact (ite_eq_right (by omega : ¬ 2+26*(P.length+1+Q.length) ≤ x)).trans h5
  intro j hj hn
  rw [he,List.mem_append,List.mem_cons] at hj
  rcases hj with hj|hj|hj
  · have hh : Slots.addr M z j < P.length := by
      change (keys M z).idxOf j < _
      rw [he,List.idxOf_append_of_mem hj]
      exact List.idxOf_lt_length_iff.mpr hj
    unfold Band C Slots.right Slots.left
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    exact h3 j hj
  · contradiction
  · have hh : P.length < Slots.addr M z j := by
      change _ < (keys M z).idxOf j
      have hd2 : ((P ++ [owner M z i]) ++ Q).Nodup := by simpa using hd
      rw [he,show P ++ owner M z i :: Q = (P++[owner M z i]) ++ Q by simp,
        List.idxOf_append_of_notMem (fun h => (List.nodup_append.mp hd2).2.2 _ h _ hj rfl)]
      simp; omega
    unfold Band C Slots.right Slots.left
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h6 j hj

end SmithOdd.Short.Geometry
