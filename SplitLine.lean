module

public import Trail

@[expose] public section

/-! Split the ordered table at the active block. The two parts share
the same starting color, because entry passes directly from 1 to the
first contact after the active block. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape
variable (M : Networks) (z : Known)
def sectionReads (J : List ℕ) := J.flatMap (atKey M z)
variable {M z} {i j : ℕ} {P Q : List ℕ}
theorem division (he : keys M z = P ++ owner M z i :: Q) :
    others M z i = (select (sectionReads M z P) i).reverse ++ select (sectionReads M z Q) i ∧
    (∀ s ∈ sectionReads M z P, s.1 < offset M z i) ∧
    (∀ s ∈ sectionReads M z Q, offset M z i < s.1) := by
  have hd : (P ++ owner M z i :: Q).Nodup := he ▸ (show (keys M z).Nodup from Slots.table_keys M z)
  have hx : offset M z i = 2+26*P.length := by
    change 2+26*(keys M z).idxOf (owner M z i) = _
    rw [he,List.idxOf_append_of_notMem (fun h => (List.nodup_append.mp hd).2.2 _ h _
      List.mem_cons_self rfl)]
    simp
  have ha : ∀ s ∈ sectionReads M z P, s.1 < offset M z i := by
    intro s hs
    obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hs
    have hh := (atKey_bound M z hk).2
    have hp : Slots.addr M z j < P.length := by
      change (keys M z).idxOf j < _
      rw [he,List.idxOf_append_of_mem hj]
      exact List.idxOf_lt_length_iff.mpr hj
    unfold Slots.right Slots.left at hh
    omega
  have hb : ∀ s ∈ sectionReads M z Q, offset M z i + 26 < s.1 := by
    intro s hs
    obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hs
    have hh := (atKey_bound M z hk).1
    have hp : P.length < Slots.addr M z j := by
      change _ < (keys M z).idxOf j
      rw [he]
      have hd2 : ((P ++ [owner M z i]) ++ Q).Nodup := by simpa using hd
      rw [show P ++ owner M z i :: Q = (P++[owner M z i]) ++ Q by simp]
      rw [List.idxOf_append_of_notMem (fun h => (List.nodup_append.mp hd2).2.2 _ h _ hj rfl)]
      simp; omega
    unfold Slots.left at hh
    omega
  refine ⟨?_,ha,fun s hs => by have := hb s hs; omega⟩
  have hc : allReads M z = sectionReads M z P ++ atKey M z (owner M z i) ++ sectionReads M z Q := by
    rw [allReads,he,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rfl
  let x := offset M z i
  have hmid (s) (hs : s ∈ atKey M z (owner M z i)) : x < s.1 ∧ s.1 < x+26 :=
    atKey_bound M z hs
  have filt (A : List Read) (p : Read → Bool) (e : Bool) (hm : ∀ s ∈ A, p s = e) :
      (select A i).filter p = if e then select A i else [] := by
    cases e
    · exact List.filter_eq_nil_iff.mpr (fun s hs => by simp [hm s (List.mem_filter.mp hs).1])
    · exact List.filter_eq_self.mpr (fun s hs => hm s (List.mem_filter.mp hs).1)
  have hb' : before (channel M z i) x = select (sectionReads M z P) i := by
    let f := fun s : Read => decide (s.1 < x)
    simp only [before,channel,hc,select,List.filter_append]
    change (select _ i).filter f ++ (select _ i).filter f ++ (select _ i).filter f = _
    rw [filt _ f true (fun s hs => decide_eq_true (ha s hs)),
        filt _ f false (fun s hs => decide_eq_false (not_lt_of_ge (hmid s hs).1.le)),
        filt _ f false (fun s hs => decide_eq_false (not_lt_of_ge
          ((Nat.le_add_right _ _).trans (hb s hs).le)))]
    simp [select]
  have he' : after (channel M z i) x = select (sectionReads M z Q) i := by
    let f := fun s : Read => decide (x+26 < s.1)
    simp only [after,channel,hc,select,List.filter_append]
    change (select _ i).filter f ++ (select _ i).filter f ++ (select _ i).filter f = _
    rw [filt _ f false (fun s hs => decide_eq_false (not_lt_of_ge
          ((ha s hs).le.trans (Nat.le_add_right _ _)))),
        filt _ f false (fun s hs => decide_eq_false (not_lt_of_ge (hmid s hs).2.le)),
        filt _ f true (fun s hs => decide_eq_true (hb s hs))]
    simp [select]
  rw [others,hb',he']

def Band (M : Networks) (z : Known) (i : ℕ) (h C : Color ℕ) (j : ℕ) :=
  Trail i h (atKey M z j) (C (Slots.left M z j)) (C (Slots.right M z j))

theorem banding {R : List ℕ} {h : Color ℕ} {a b : Bool}
    (he : keys M z = P ++ Q ++ R)
    (ht : Trail i h (sectionReads M z Q) a b) :
    ∃ C, C (2+26*P.length) = a ∧ C (2+26*(P.length+Q.length)) = b ∧
      ∀ j ∈ Q, Band M z i h C j := by
  induction Q generalizing P a with
  | nil => cases ht; exact ⟨fun _ => b,rfl,rfl,by simp⟩
  | cons j Q ih =>
    have hd : (P ++ j::Q ++ R).Nodup := he ▸ (show (keys M z).Nodup from Slots.table_keys M z)
    have hj : Slots.left M z j = 2+26*P.length := by
      change 2+26*(keys M z).idxOf j = _
      rw [he,List.idxOf_append_of_mem (List.mem_append_right _ List.mem_cons_self),
        List.idxOf_append_of_notMem (fun h => (List.nodup_append.mp hd.of_append_left).2.2 _ h _
          List.mem_cons_self rfl)]
      simp
    have hn (k) (hk : k ∈ Q) : Slots.right M z j ≤ Slots.left M z k := by
      change _ ≤ 2+26*(keys M z).idxOf k
      have he' : keys M z = (P++[j]) ++ (Q++R) := by rw [he]; simp
      rw [he',List.idxOf_append_of_notMem (fun h =>
        (List.nodup_append.mp (he' ▸ (show (keys M z).Nodup from Slots.table_keys M z))).2.2
          _ h _ (List.mem_append_left _ hk) rfl),List.length_append,List.length_singleton]
      unfold Slots.right; omega
    rw [sectionReads,List.flatMap_cons] at ht
    obtain ⟨c,hc,ht⟩ := ht.split
    obtain ⟨C,h₁,h₂,hq⟩ := ih (P := P++[j]) (by rw [he]; simp) ht
    rw [List.length_append,List.length_singleton] at h₁ h₂
    refine ⟨Function.update C (Slots.left M z j) a,by simp [hj],?_,?_⟩
    · rw [List.length_cons,Function.update_of_ne (by omega),
        show P.length+(Q.length+1) = P.length+1+Q.length by omega,h₂]
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · unfold Band Slots.right
      rw [Function.update_self,Function.update_of_ne (by omega),hj,
        show 2+26*P.length+26 = 2+26*(P.length+1) by omega,h₁]
      exact hc
    have hl := hn k hk
    unfold Slots.right at hl
    unfold Band Slots.right
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hq k hk
end SmithOdd.Short.Geometry
