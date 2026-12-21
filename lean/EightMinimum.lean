import Eight

/-! A sharp local bound. Replace just one ring edge by an even number
of vertices. The six new contacts each have one fixed partner among
these vertices and contacts. Passive settings must reproduce the signal
independently of the color of the old through path. Only these necessary
conditions are used below. -/
namespace SmithOdd.Hub.Eight
open Network Pairing

/-- No two distinct contacts are paired together in both signals. -/
private def block (y : Bool) (i : ℕ) := if y then i%3 else i/2

private theorem separates :
    ∀ i j : Fin 6, block false i = block false j → block true i = block true j → i = j := by
  decide +kernel

private theorem valid (y : Bool) (a : ℕ) :
    Respects (signal 0 y) (fun i => decide (block y i = a)) := by
  cases y <;> simp [Respects,signal,block]

/-- 0,...,n-1 are new positions and n,...,n+5 are read contacts.
When y = false the first new position belongs to the old path. -/
structure SeparateRead (n : ℕ) where
  even : n%2 = 0
  mate : Fin 6 → Fin (n+6)
  distinct : ∀ i, (mate i).val ≠ n+i.val
  extend : ∀ y (g : Color ℕ) (a : Bool), Respects (signal 0 y) g →
    ∃ f : Color ℕ, (∀ i : Fin 6, f (n+i.val) = g i) ∧
      (∀ i, f (mate i) = g i) ∧ (y = false → 0 < n → f 0 = a)

variable {n : ℕ}

private theorem SeparateRead.inside (S : SeparateRead n) (i : Fin 6) :
    0 < (S.mate i).val ∧ (S.mate i).val < n := by
  have h : (S.mate i).val < n := by
    by_contra! hn
    let j : Fin 6 := ⟨(S.mate i).val-n,by omega⟩
    have he : (S.mate i).val = n+j.val := by simp [j,Nat.add_sub_of_le hn]
    have eq (y : Bool) : block y i = block y j := by
      obtain ⟨f,hg,hf,_⟩ := S.extend y _ false (valid y (block y j))
      have hi := hf i
      rw [he,hg j] at hi
      simpa using hi.symm
    have := separates i j (eq false) (eq true)
    exact S.distinct i (he.trans (by rw [this]))
  refine ⟨?_,h⟩
  obtain ⟨f,_,hf,ha⟩ := S.extend false (fun _ => true) false (fun _ _ => rfl)
  have hi := hf i
  by_contra! hz
  rw [show (S.mate i).val = 0 by omega,ha rfl (by omega)] at hi
  contradiction

theorem lower (S : SeparateRead n) : 8 ≤ n := by
  let p : Fin 6 → Fin (n-1) := fun i => ⟨(S.mate i).val-1,by have := S.inside i; omega⟩
  have hin : Function.Injective p := by
    intro i j hij
    have e := congrArg Fin.val hij
    change (S.mate i).val-1 = (S.mate j).val-1 at e
    have hm : (S.mate i).val = (S.mate j).val := by
      have := S.inside i; have := S.inside j; omega
    have eq (y : Bool) : block y i = block y j := by
      obtain ⟨f,_,hf,_⟩ := S.extend y _ false (valid y (block y j))
      have hi := hf i
      rw [hm,hf j] at hi
      simpa using hi.symm
    exact separates i j (eq false) (eq true)
  have h := Fintype.card_le_of_injective p hin
  simp only [Fintype.card_fin] at h
  have := S.even
  omega

/-- The contact attachments of the displayed read, in terminal order. -/
def attachment : Fin 6 → Fin 14 := ![5,6,3,4,1,2]

theorem actual : ((List.range 6).map (fun i =>
    ((attachment (Fin.ofNat 6 i)).val,8+i))).Perm wires.tail := by
  decide +kernel

def witness : SeparateRead 8 where
  even := rfl
  mate := attachment
  distinct := by decide +kernel
  extend _ g a _ := by
    let f := fun i : ℕ => if i < 8 then
      (if i = 0 ∨ i = 7 then a else g ([0,4,5,2,3,0,1][i]?.getD 0)) else g (i-8)
    refine ⟨f,?_,?_,fun _ _ => rfl⟩
    · intro i; simp [f]
    · intro i; fin_cases i <;> rfl

theorem minimum : IsLeast {k | Nonempty (SeparateRead k)} 8 :=
  ⟨⟨witness⟩, fun _ h => lower (Classical.choice h)⟩

end SmithOdd.Hub.Eight
#print axioms SmithOdd.Hub.Eight.lower
#print axioms SmithOdd.Hub.Eight.minimum
