module
public import SmithOdd.ReadChain

/-! Terminal assignment. The designated occurrence goes first and is
negated. The remaining occurrences may arrive in any permutation, for
instance along the return through the earlier and later blocks. -/
@[expose] public section
namespace SmithOdd.Hub.ReadChain
open Network Pairing

variable (name cap order : ℕ → ℕ)

def reserved : Pairing.Wiring := [(cap 0,cap 1),(cap 2,cap 3),(cap 4,cap 5)]

def pin (i : ℕ) :=
  if i < 8 then name (Store.shift (order 0) (Site.permute i))
  else if i < 14 then cap (i-8)
  else name (Store.shift (order ((i-14)/6+1)) (2+(i-14)%6))

@[simp] theorem pin_zero : pin name cap order 0 = name 0 := rfl

theorem pin_extra (j i : ℕ) (hi : i < 6) :
    pin name cap order (14+6*j+i) = name (Store.shift (order (j+1)) (2+i)) := by
  rw [pin,ite_eq_right (by omega),ite_eq_right (by omega),
    show (14+6*j+i-14)/6 = j by omega,show (14+6*j+i-14)%6 = i by omega]

def contacts (j : ℕ) := (List.range' 2 6).map (name ∘ Store.shift j)

private theorem first_pins :
    ((positive 14).map (pin name cap order)).Perm
      (ends (reserved cap) ++ [name 1] ++ contacts name (order 0)) := by
  let h := fun i : ℕ => if i < 8 then name (Store.shift (order 0) i) else cap (i-8)
  have hp : [1,2,5,6,3,4,7,8,9,10,11,12,13].Perm
    [8,9,10,11,12,13,1,2,3,4,5,6,7] := by decide +kernel
  exact hp.map h

private theorem extra_pins (k : ℕ) :
    ((positive (14+6*k)).map (pin name cap order)).Perm
      (ends (reserved cap) ++ [name 1] ++ contacts name (order 0) ++
        (List.range k).flatMap (fun i => contacts name (order (i+1)))) := by
  induction k with
  | zero => rw [List.range_zero,List.flatMap_nil,List.append_nil]; exact first_pins ..
  | succ k ih =>
    rw [show 14+6*(k+1) = 14+6*k+6 by omega,positive,List.range_add,
      pos_range (show 0 < 14+6*k by omega),List.cons_append,List.tail_cons,List.map_append,
      List.map_map,List.range_succ (n := k),List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
    refine ih.append (List.Perm.of_eq ?_)
    unfold contacts
    rw [List.range'_eq_map_range,List.map_map]
    exact List.map_congr_left fun i hi => pin_extra name cap order k i (List.mem_range.mp hi)

private theorem all_contacts (n : ℕ) :
    (List.range n).flatMap (contacts name) = (List.range' 2 (6*n)).map name := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.mul_succ,
      ← List.range'_append_1,List.map_append,contacts,List.range'_eq_map_range (s := 2) (n := 6),
      List.range'_eq_map_range (s := 2+6*n),List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Store.shift,ite_eq_right (show ¬ 2+i < 2 by omega)]
    congr 1; omega

def Order (k n : ℕ) :=
  (order 0 :: (List.range k).map (fun i => order (i+1))).Perm (List.range n)

theorem pins {k n : ℕ} (hp : Order order k n) :
    ((positive (14+6*k)).map (pin name cap order)).Perm
      (ends (reserved cap) ++ (positive (6*n+2)).map name) := by
  have h := hp.flatMap_right (contacts name)
  rw [List.flatMap_cons,List.flatMap_map,all_contacts] at h
  have hz : positive (6*n+2) = 1 :: List.range' 2 (6*n) := by
    simp [positive,List.range_eq_range',List.range'_succ]
  rw [hz,List.map_cons,← List.singleton_append,← List.append_assoc]
  apply (extra_pins name cap order k).trans
  rw [List.append_assoc (ends _ ++ [name 1])]
  exact h.append_left _

theorem first_signal (b : Bool) (f : Color ℕ) :
    Respects (ChordCore.target (!b)) (f ∘ pin name cap order) ↔
      f (name 0) = f (name 1) ∧ Respects (Store.piece (order 0) (!b)) (f ∘ name) ∧
        Respects (reserved cap) f := by
  rw [Store.piece,Tape.rename_respects]
  cases b <;> simp [ChordCore.target,signal,Respects,reserved,pin,Site.permute,Store.shift] <;> grind

theorem extra_signal (j : ℕ) (b : Bool) (f : Color ℕ) :
    Respects (signal (14+6*j) b) (f ∘ pin name cap order) ↔
      Respects (Store.piece (order (j+1)) b) (f ∘ name) := by
  rw [Store.piece,Tape.rename_respects]
  have h (i : ℕ) (hi : i < 6) := pin_extra name cap order j i hi
  cases b <;> simp only [signal,Bool.false_eq_true,ite_false,ite_true,Respects,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Function.comp_apply,
    h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  all_goals rw [show pin name cap order (14+6*j) = _ from h 0 (by decide)]

private theorem blocks {E : ℕ → Pairing.Wiring} {xs : List ℕ} {f : Color ℕ} :
    Respects (xs.flatMap E) f ↔ ∀ i ∈ xs, Respects (E i) f := by
  constructor
  · exact fun h i hi e he => h _ (List.mem_flatMap.mpr ⟨i,hi,he⟩)
  · intro h e he
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact h i hi e he

theorem matching {dirs : List Bool} {n : ℕ} (hp : Order order dirs.length n)
    (b : Bool) (f : Color ℕ) :
    Respects ((build dirs).response.target b) (f ∘ pin name cap order) ↔
      (f (name 0) = f (name 1) ∧ Respects (Store.entries (List.range n) (!b)) (f ∘ name)) ∧
        Respects (reserved cap) f := by
  have he : Respects (Store.entries (List.range n) (!b)) (f ∘ name) ↔
      Respects (Store.piece (order 0) (!b)) (f ∘ name) ∧
      Respects (signals dirs.length (!b)) (f ∘ pin name cap order) := by
    have hs : Respects (Store.entries (List.range n) (!b)) (f ∘ name) ↔
        Respects (Store.entries (order 0 :: (List.range dirs.length).map
          (fun i => order (i+1))) (!b)) (f ∘ name) := by
      rw [Store.entries,Store.entries,blocks,blocks]
      simp only [hp.mem_iff]
    rw [hs,Store.entries,List.flatMap_cons,respects_append,signals,List.flatMap_map,
      blocks,blocks]
    simp only [extra_signal]
  rw [(layout dirs).2.2.2.2 b,respects_append,first_signal,he]
  tauto

end SmithOdd.Hub.ReadChain
