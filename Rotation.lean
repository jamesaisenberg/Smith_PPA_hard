module

public import Mathlib.Data.List.GetD
public import SmithOdd.HubWalk
public import SmithOdd.HubVerifier

@[expose] public section

/-! Thomason's rotation argument. A pivot is a zero-based index i, so the
edge from the last vertex goes to the vertex at index i. -/
namespace SmithOdd.Rotate
open Cslib.Complexity Hub

def G (x : Instance) := x.val.1
def Q (x : Instance) := x.val.2
def last (p : List ℕ) := p.getD (p.length-1) 0

structure Path (x : Instance) (p : List ℕ) : Prop where
  nodup : p.Nodup
  mem : ∀ v, v ∈ p ↔ v ∈ (G x).vertices
  len : 3 ≤ p.length
  first : p.take 2 = (Q x).take 2
  chain : p.IsChain (G x).toSimpleGraph.Adj

def closes (x : Instance) (p : List ℕ) := (G x).toSimpleGraph.Adj (last p) (p.getD 0 0)
def pivots (x : Instance) (p : List ℕ) :=
  (List.range p.length).filter fun i =>
    decide (1 ≤ i) && decide (i+2 < p.length) && (G x).adjBool (last p) (p.getD i 0)
def turn (p : List ℕ) (i : ℕ) := p.take (i+1) ++ (p.drop (i+1)).reverse

variable {x : Instance} {p : List ℕ} {i : ℕ}
theorem pivot_iff : i ∈ pivots x p ↔
    1 ≤ i ∧ i+2 < p.length ∧ (G x).toSimpleGraph.Adj (last p) (p.getD i 0) := by
  simp only [pivots,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Graph.adjBool_eq_true_iff]
  grind

theorem last_eq {p : List ℕ} (h : 0 < p.length) :
    p.getLast? = some (last p) := by
  rw [last,List.getLast?_eq_getElem?,List.getD_eq_getElem _ _ (by omega),
    List.getElem?_eq_getElem (by omega)]

theorem tour_iff (hp : Path x p) : IsTour (G x) p ↔ closes x p := by
  have h := hp.len
  have he := last_eq (p:=p) (by omega)
  cases p with
  | nil => simp at h
  | cons a t =>
    simp only [IsTour,hp.nodup,hp.mem,h,Cycle.chain_coe_cons, true_and,implies_true,closes,List.getD_cons_zero]
    rw [← List.cons_append]
    constructor
    · intro hc
      obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp he
      rw [hl,List.append_assoc] at hc
      exact List.isChain_pair.mp hc.right_of_append
    · intro hc
      apply hp.chain.append (List.IsChain.singleton _)
      simpa [he] using hc

theorem initial (x : Instance) : Path x (Q x) := by
  have h : IsTour (G x) (Q x) := x.property.2
  refine ⟨h.1,h.2.1,h.2.2.1,rfl,?_⟩
  have hc := h.2.2.2
  rw [Cycle.chain_coe_iff_isChain_append_take_one] at hc
  exact hc.left_of_append

theorem turn_perm (p : List ℕ) (i : ℕ) : (turn p i).Perm p := by
  simpa only [turn,List.take_append_drop] using (List.reverse_perm (l:=p.drop (i+1))).append_left (p.take (i+1))

@[simp] theorem turn_len (p : List ℕ) (i : ℕ) : (turn p i).length = p.length :=
  (turn_perm p i).length_eq

theorem fixed (hi : i+2 < p.length) : (turn p i).getD i 0 = p.getD i 0 := by
  have h : i < (p.take (i+1)).length := by simp; omega
  simp [turn,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem tail_end (hi : i+2 < p.length) : last (turn p i) = p.getD (i+1) 0 := by
  have he := last_eq (p:=turn p i) (by rw [turn_len]; omega)
  have ht : (p.drop (i+1)).head? = some (p.getD (i+1) 0) := by
    rw [List.head?_drop,List.getElem?_eq_getElem (by omega),List.getD_eq_getElem _ _ (by omega)]
  simpa [turn,List.getLast?_append,ht,eq_comm] using he

theorem invol (hi : i+2 < p.length) : turn (turn p i) i = p := by
  have he : (p.take (i+1)).length = i+1 := by simp; omega
  unfold turn
  rw [List.take_append_of_le_length he.ge,List.take_take,min_self,
    List.drop_append_of_le_length he.ge,List.drop_eq_nil_of_le he.le,List.nil_append,
    List.reverse_reverse,List.take_append_drop]

theorem change (hp : Path x p) (hi : i+2 < p.length) : turn p i ≠ p := by
  intro he
  have h := tail_end hi
  rw [he,last,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega),
    hp.nodup.getElem_inj_iff] at h
  omega

theorem move (hp : Path x p) (hi : i ∈ pivots x p) :
    Path x (turn p i) ∧ i ∈ pivots x (turn p i) := by
  obtain ⟨hs,hl,ha⟩ := pivot_iff.mp hi
  constructor
  · refine ⟨(turn_perm p i).nodup_iff.mpr hp.nodup,
      fun v => (turn_perm p i).mem_iff.trans (hp.mem _), by rw [turn_len]; exact hp.len,?_,?_⟩
    · rw [turn,List.take_append_of_le_length (by simp;omega),List.take_take,min_eq_left (by omega),hp.first]
    · apply (hp.chain.take _).append
      · rw [List.isChain_reverse]; exact (hp.chain.drop _).imp fun _ _ e => e.symm
      have hf : (p.take (i+1)).getLast? = some (p.getD i 0) := by
        rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left (by omega),Nat.add_sub_cancel,
            List.getElem?_take,ite_eq_left (by omega), List.getElem?_eq_getElem (by omega),
            List.getD_eq_getElem _ _ (by omega)]
      have he : (p.drop (i+1)).getLast? = some (last p) := by
        rw [List.getLast?_eq_getElem?,List.length_drop,List.getElem?_drop,
          show i+1+(p.length-(i+1)-1) = p.length-1 by omega,← List.getLast?_eq_getElem?]
        exact last_eq (by omega)
      simpa [hf,he] using ha.symm
  · rw [pivot_iff,turn_len,tail_end hl,fixed hl,List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    exact ⟨hs,hl,(hp.chain.getElem i (by omega)).symm⟩
end SmithOdd.Rotate
