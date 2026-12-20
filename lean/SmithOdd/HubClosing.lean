module
public import SmithOdd.HubAssemblyPoly
public import SmithOdd.HubStores
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Turn a legal list of commands returning the pivot to its initial
partner into a finite ring word. Its k-th row is the matching after k
steps, and the extra exit after the last command can never pass. -/
@[expose] public section

namespace SmithOdd.Pairing

open Network Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {n k : ℕ} {W cmds E : Wiring}

structure Closing (n : ℕ) (W cmds : Wiring) : Prop where
  initial : Matches n W
  legal : legalWord W cmds = true
  long : 2 ≤ cmds.length
  pivot : partner 0 (cmds.foldl step W) = partner 0 W

def front (cmds : Wiring) := cmds.getD 0 (0,0)
def interior (cmds : Wiring) := cmds.tail.reverse.tail.reverse
def rear (cmds : Wiring) := front cmds.reverse

theorem parts (h : 2 ≤ cmds.length) :
    cmds = front cmds :: (interior cmds ++ [rear cmds]) := by
  obtain ⟨a,cs,rfl⟩ := List.exists_cons_of_ne_nil
    (show cmds ≠ [] from fun he => by simp [he] at h)
  obtain ⟨b,cs',hb⟩ := List.exists_cons_of_ne_nil
    (show cs.reverse ≠ [] from fun he => by simp [List.reverse_eq_nil_iff.mp he] at h)
  have hcs : cs = cs'.reverse ++ [b] := by simpa using congrArg List.reverse hb
  simp [hcs,front,interior,rear,List.getD_eq_getElem?_getD]

namespace Closing

variable (h : Closing n W cmds)

include h in
theorem packed : legalWord W (front cmds :: (interior cmds ++ [rear cmds])) = true :=
  (congrArg (legalWord W) (parts h.long)).symm.trans h.legal

include h in
theorem complete : (rear cmds).1 = partner 0 W := by
  have hp := h.pivot
  conv at hp => lhs; arg 2; arg 3; rw [parts h.long]
  rw [List.foldl_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] at hp
  exact hp

def word : Hub.Word := ⟨n,W,front cmds,interior cmds,rear cmds,h.initial,h.packed,h.complete⟩

theorem length : cmds.length = h.word.cmds.length + 2 := by
  simpa [word] using congrArg List.length (parts h.long)

theorem size : h.word.size = 2*cmds.length+2 := by
  unfold Hub.Word.size ringSize
  rw [h.length]
  omega

theorem row (k : ℕ) : h.word.row k = stateAt W cmds k := by
  change displayed W (front cmds) (interior cmds) (rear cmds) k = _
  conv => rhs; unfold stateAt; rw [parts h.long]
  unfold displayed atRow
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk]
  by_cases hi : k ≤ (interior cmds).length+1
  · rw [ite_eq_left hi]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [List.take_succ_cons,List.take_append_of_le_length (by omega),List.foldl_cons]
    rfl
  · rw [ite_eq_right hi,List.take_of_length_le (by simp; omega),List.foldl_cons,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl

theorem exit (he : Matches n E) (hk : k ≤ cmds.length) :
    Test n W (front cmds) (interior cmds) E (Ring.exitRow h.word.size (2*k+1)) ↔
      ¬ (Passes n (stateAt W cmds k) E ↔ Passes n (stateAt W cmds (k+1)) E) := by
  rw [← h.row,← h.row]
  exact h.word.test he (by rw [h.length] at hk; exact hk)

theorem no_extra (he : Matches n E) :
    ¬ Test n W (front cmds) (interior cmds) E
      (Ring.exitRow h.word.size (2*cmds.length+1)) := by
  rw [h.exit he (le_refl _)]
  simp [stateAt,List.take_of_length_le]

theorem mark {A B : Wiring} {c : Wire} (he : cmds = A ++ [c] ++ B)
    (ha : 1 ≤ A.length) (hb : 1 ≤ B.length) :
    ∃ j < h.word.cmds.length, 2*A.length+1 = 2*j+3 ∧
      target h.word.cmds j = c.1 ∧ h.word.row A.length = A.foldl step W ∧
      h.word.row (A.length+1) = step (A.foldl step W) c := by
  have hal : A.length < cmds.length-1 := by rw [he]; simp; omega
  refine ⟨A.length-1,by have := h.length; omega,by omega,?_,?_,?_⟩
  · have hx : cmds[A.length]? = some c := by
      rw [he,List.append_assoc,List.getElem?_append_right le_rfl]
      simp
    conv at hx => lhs; arg 1; rw [parts h.long]
    have hh := h.length
    rw [show A.length = A.length-1+1 by omega,List.getElem?_cons_succ,
      List.getElem?_append_left (by change _ < h.word.cmds.length; omega)] at hx
    simp [word,target,hx]
  · rw [h.row,stateAt,he,List.append_assoc,List.take_left]
  · rw [h.row,stateAt,he,show A.length+1 = (A ++ [c]).length by simp,List.take_left,
      List.foldl_append,List.foldl_cons,List.foldl_nil]

variable {α : Type} {enc : α ↪ List Bool} {count : α → ℕ} {base code : α → Wiring}

theorem poly (valid : ∀ x, Closing (count x) (base x) (code x))
    (hw : ComputableInPolyTime base enc encEdgeList)
    (hc : ComputableInPolyTime code enc encEdgeList) :
    Hub.Word.Poly enc (fun x => (valid x).word) :=
  ⟨hw,listGetDWithInput hc (.const 0) (0,0),by simp only [word,interior]; fun_prop⟩

end Closing
end SmithOdd.Pairing
