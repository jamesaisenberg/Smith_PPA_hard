module

public import SmithOdd.LeafCopy
public import SmithOdd.SelectorBlock

@[expose] public section

/-! Ordinary transitions around the selector. The extra A test in
the left boundary of the selector belongs only to that boundary.
Its actual guard is guardY and its two sides use SelectorBlock. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def source := LC M z ++ zeros (copyR M z)
def needA := requireOne (A M z,false)
def allow := (test, (A M z,true), (x M z,false), (x M z,false))
def guardY := allow M z :: source M z
def first := choose (needA M z :: Net.zero (y M z) :: source M z) (x M z)
def pivot : Step :=
  (y M z, needA M z :: guardY M z, (Block.write,hot,hot,(y M z,false)), false)

def filters : List Spec :=
  [allow M z,
    (test,(T M z,true),(y M z,false),(y M z,false)),
    (test,(x M z,false),(y M z,false),(y M z,false)),
    (test,(spanL M z,false),(x M z,true),(y M z,true))]
def selected := filters M z ++ LC M z
def veto : Spec := (test,port (DL M z) 3,(x M z,false),(x M z,false))
def publicStep := check (selected M z ++ zeros (copyR M z)) (veto M z)
def forwardWrites := writes (veto M z :: selected M z) (copyR M z)
def backSteps := choose (RC M z ++ zeros (copyL M z)) 1 :: writes (RC M z) (copyL M z)
def rest := publicStep M z :: (forwardWrites M z ++ undo (backSteps M z))
def program := first M z :: pivot M z :: rest M z

variable {M z} {v : Setting} {l : Left z.val}

theorem enter (M : Books) (z : Known) (v : Setting) :
    ¬ Before v (first M z) ∧ (After v (first M z) ↔ Before v (pivot M z)) := by
  simp only [Before,After,At,first,pivot,choose,Script.guard,op,reverse,Script.stop,
    pass_cons,needA,require_iff,guardY]
  simp [allow,eval,Block.choice,Block.write,Block.read,Net.zero,test]
  tauto

theorem selector_guard (M : Books) (z : Known) (v : Setting) :
    Pass v (guardY M z) ↔ Pass v (source M z) ∧ (v (A M z) || !v (x M z)) = true := by
  simp [guardY,pass_cons,allow,eval,test,Block.read]
  tauto

theorem selector_before (M : Books) (z : Known) (v : Setting) :
    Before v (pivot M z) ↔ Pass v (source M z) ∧ SelectorBlock.old (v (A M z)) (v (y M z)) = true := by
  simp only [Before,At,pivot,Script.guard,op,reverse,pass_cons,needA,require_iff,selector_guard]
  simp [eval,Block.write,Block.read,SelectorBlock.old]
  tauto

theorem LS.filters_iff (hs : LS M z v l) (hv : v 0 = false) (hl : l.ok) :
    Pass v (filters M z) ↔ select l.colors (v (x M z)) (v (y M z)) = true := by
  obtain ⟨ha,ht,hb,_⟩ := hs.controls hv hl
  simp only [filters,Pass,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true,
    eval,allow,test,Block.read,ha,ht,hb]
  cases l.colors <;> cases v (x M z) <;> cases v (y M z) <;> decide

theorem LS.veto_iff (hs : LS M z v l) (hv : v 0 = false) (hl : l.ok) :
    eval (veto M z) v true = true ↔ (!l.leaf || !v (x M z)) = true := by
  have he := (hs.controls hv hl).2.2.2
  simp only [veto,eval,test,he]
  simp [Block.read]

theorem selector_after (M : Books) (z : Known) (hv : v 0 = false) :
    Before v (publicStep M z) ↔ Pass v (source M z) ∧
      ((v (A M z) || !v (x M z)) &&
        SelectorBlock.new (v (A M z)) (v (T M z)) (v (x M z)) (v (y M z))) = true := by
  have he : Before v (publicStep M z) ↔ Pass v (filters M z) ∧ Pass v (source M z) := by
    simp [Before,At,publicStep,selected,source,check,Script.guard,op,reverse,eval,
      veto,test,pass_append]
  rw [he, and_comm]
  apply and_congr_right
  intro hs
  obtain ⟨l,hl,ht⟩ := (LC_iff M z hv).mp ((pass_append ..).mp hs).1
  obtain ⟨ha,hb,_⟩ := ht.controls hv hl
  rw [ha,hb,ht.filters_iff hv hl]
  rfl

def seen (M : Books) (z : Known) (v : Setting) (l : Left z.val) : Undirected.Event z.val :=
  ⟨l,v (x M z),v (y M z)⟩

theorem selected_iff (M : Books) (z : Known) (hv : v 0 = false) :
    Pass v (selected M z) ↔ ∃ l, LS M z v l ∧ prior (seen M z v l) := by
  rw [selected,pass_append,LC_iff M z hv]
  constructor
  · rintro ⟨h,⟨l,hl,hs⟩⟩
    exact ⟨l,hs,hl,(hs.filters_iff hv hl).mp h⟩
  rintro ⟨l,hs,hl,h⟩
  exact ⟨(hs.filters_iff hv hl).mpr h,l,hl,hs⟩

theorem approved_iff (M : Books) (z : Known) (hv : v 0 = false) :
    Pass v (veto M z :: selected M z) ↔
      ∃ l, l.ok ∧ LS M z v l ∧ passes l (v (x M z),v (y M z)) := by
  rw [pass_cons,selected_iff M z hv]
  constructor
  · rintro ⟨h,l,hs,hp⟩
    exact ⟨l,hp.1,hs,hp,(hs.veto_iff hv hp.1).mp h⟩
  rintro ⟨l,hl,hs,hp,h⟩
  exact ⟨(hs.veto_iff hv hl).mpr h,l,hs,hp⟩

theorem public_before (M : Books) (z : Known) (v : Setting) :
    Before v (publicStep M z) ↔ Pass v (selected M z) ∧ Pass v (zeros (copyR M z)) := by
  simp [Before,At,publicStep,check,Script.guard,op,reverse,eval,veto,test,pass_append]

theorem public_after (M : Books) (z : Known) (v : Setting) :
    After v (publicStep M z) ↔
      Pass v (veto M z :: selected M z) ∧ Pass v (zeros (copyR M z)) := by
  simp only [After,At,publicStep,check,Script.guard,op,reverse,pass_append,pass_cons,Bool.not_false]
  tauto

theorem back_walk (M : Books) (z : Known) (hv : v 0 = false) :
    Walk v (backSteps M z) False (middle M z v) := by
  have hw := (writes_walk v (RC M z) (copyL M z)).right (backward_middle M z hv)
  rw [backSteps,Walk]
  simp only [Before,After,At,choose,Script.guard,reverse,op,Script.stop,eval,Block.choice,
    pass_append]
  simpa using hw

theorem forward_walk (M : Books) (z : Known) (hv : v 0 = false) :
    Walk v (forwardWrites M z) (After v (publicStep M z)) (middle M z v) := by
  refine ((writes_walk v _ _).left (public_after M z v)).right ?_
  rw [approved_iff M z hv,forward_middle M z hv]

theorem rest_walk (M : Books) (z : Known) (hv : v 0 = false) :
    Walk v (rest M z) (Before v (publicStep M z)) False := by
  rw [rest,Walk]
  exact ⟨Iff.rfl,(forward_walk M z hv).append (back_walk M z hv).undo⟩

end SmithOdd.Undirected.Book
