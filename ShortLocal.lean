module

public import ShortLength

@[expose] public section

/-! Matchings along the real forward and inverse selector routes. Every prefix
of a noncentral visit has the inert truth value. The sole exceptional command
of a center is the third pairing, at relative command offset two. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Steps

variable {v : Setting} {H : Bank} {b : Armed}

theorem sound (v : Setting) (b : Sel) :
    Sound (fun _ => True) (fun _ => Fast.routes) (fun _ => seen v b) :=
  Fast.sound ..

theorem side_eval (v : Setting) (b : Sel) (d : Bool) :
    seen v b (side Fast.routes d) ↔ Steps.eval v b d = true := by
  cases d
  · exact end_test b v false
  · exact end_test b v true

theorem Safe.endpoint (h : Safe v H b) (ho : ok v H) : Steps.eval v b.1 b.2 = true := by
  apply (side_eval ..).mp
  have hs (q : Bool) : side Fast.routes q ∈ history Fast.start
      (if q then Fast.after else Fast.before) := by
    have hm := state_mem (base Fast.routes) (route Fast.routes q)
      (route Fast.routes q).length
    rw [stateAt,List.take_length] at hm
    cases q <;> exact hm
  exact ((h _ (hs _)).mpr ho).2

def beforeRow (d : Bool) (k : Bool) :=
  if k then base Fast.routes else side Fast.routes d
def afterRow (d : Bool) (k : Bool) :=
  if k then side Fast.routes d else base Fast.routes

/-- The emitted inverse word is the actual undo schedule, whose partial
states need not be syntactically identical to the earlier lists of pairs. -/
theorem Safe.physical (h : Safe v H b) (d : Bool) :
    let U := beforeRow b.2 d
    let C := localWord (.route b d)
    legalWord U C = true ∧ SameMates (C.foldl step U) (afterRow b.2 d) ∧
      ∀ k, (ok v H ∧ seen v b.1 (stateAt U C k)) ↔ ok v H := by
  cases d
  · refine ⟨(Fast.good.retreat b.2).1,(Fast.good.retreat b.2).2,?_⟩
    intro k
    exact ⟨And.left,fun ho => ⟨ho,(sound v b.1).backwards (i := 0) trivial
      Fast.good b.2 ((side_eval ..).mpr (h.endpoint ho)) k⟩⟩
  · refine ⟨Fast.good.paths b.2,.refl _,?_⟩
    intro k
    exact ⟨And.left,fun ho => ⟨ho,(sound v b.1).preserve 0 trivial b.2
      ((side_eval ..).mpr (h.endpoint ho)) k⟩⟩

theorem center_physical (v : Setting) (c : Center) :
    let U := side Fast.routes c.rev
    let C := localWord (fire c)
    legalWord U C = true ∧ SameMates (C.foldl step U) (side Fast.routes (!c.rev)) ∧
    ∀ k, (ready v c.guard ∧ seen v c.main (stateAt U C (k-2))) ↔
      if k ≤ 2 then Steps.old v c else Steps.new v c := by
  obtain ⟨hl,he⟩ := Fast.good.transition c.rev
  refine ⟨hl,he,?_⟩
  intro k
  by_cases hk : k ≤ 2
  · simp only [hk,↓reduceIte,stateAt,Nat.sub_eq_zero_of_le hk,List.take_zero,List.foldl_nil,
      side_eval,Steps.old]
  · have ht : (localWord (fire c)).length ≤ k-2 := by change 1 ≤ k-2; omega
    have hh := (sound v c.main).equiv 0 trivial _ _
      (((Fast.good.sparse c.rev).run hl).1) (Fast.good.sparse (!c.rev)) he
    change seen v c.main ((localWord (fire c)).foldl step (side Fast.routes c.rev)) ↔
      seen v c.main (side Fast.routes (!c.rev)) at hh
    simp only [hk,↓reduceIte,stateAt,List.take_of_length_le ht,hh,side_eval,Steps.new]

end SmithOdd.Short.Visits
