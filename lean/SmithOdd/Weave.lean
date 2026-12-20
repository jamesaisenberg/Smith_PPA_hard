module
public import SmithOdd.Frame
public import SmithOdd.Suppress

/-! Emit the fixed wires of a ring program. A split emits one new pair
and substitutes its other leg in the remaining wiring. -/

@[expose] public section
namespace SmithOdd.Tape
open Network Function
variable {V U : Type} [DecidableEq V]

def rename (b : V → U) (E : Wires V) : Wires U :=
  E.map fun e => (b e.1, b e.2)

omit [DecidableEq V] in
theorem rename_ends (b : V → U) (E : Wires V) : ends (rename b E) = (ends E).map b := by
  simp [ends,rename,List.flatMap_map,List.map_flatMap]

omit [DecidableEq V] in
@[simp] theorem rename_respects (b : V → U) (E : Wires V) (c : Color U) :
    Respects (rename b E) c ↔ Respects E (c ∘ b) := by simp [Respects,rename]

variable (p x : V) (a : ℕ → V) (M : ℕ → Wires V) (loc : ℕ → U)

def weave : ℕ → (V → U) → Wires U
  | 0, b => rename (update b p (loc 2)) (M 0)
  | i+1, b => (b (a i),loc (2*i+4)) :: weave i (update b (a i) (loc (2*i+3)))

def emit (m : ℕ) (b : V → U) : Wires U :=
  (loc 0,b p) :: (loc (2*m+5),b x) :: (loc 1, loc (2*m+4)) ::
    weave p a M loc m (update b x (loc (2*m+3)))

private theorem push (b : V → U) (c : Color U) (y : V) (v : U) :
    c ∘ update b y v = update (c ∘ b) y (c v) := by
  funext z; by_cases h : z = y <;> simp [h]

theorem weave_iff (m : ℕ) (b : V → U) (c : Color U) :
    Respects (weave p a M loc m b) c ↔ Fixed p a M m (c ∘ b) (body (c ∘ loc)) := by
  induction m generalizing b with
  | zero => simp [weave,Fixed,push,body]
  | succ i ih => simp [weave,Fixed,ih,push,body]

theorem emit_iff (m : ℕ) (b : V → U) (c : Color U) :
    Respects (emit p x a M loc m b) c ↔ Closed p x a M m (c ∘ b) (c ∘ loc) := by
  simp [emit,weave_iff,Closed,push]

private theorem replace_once {S : List V} {v : V} (hd : S.Nodup) (hv : v ∈ S)
    (b : V → U) (z : U) :
    (b v :: S.map (update b v z)).Perm (z :: S.map b) := by
  have hp := List.perm_cons_erase hv
  have hm : (S.erase v).map (update b v z) = (S.erase v).map b := by
    apply List.map_congr_left
    intro y hy
    have hne : y ≠ v := by rintro rfl; exact (List.nodup_cons.mp (hp.nodup_iff.mp hd)).1 hy
    simp [hne]
  apply (List.Perm.cons _ (hp.map _)).trans
  simp only [List.map_cons,hm,update_self]
  exact (List.Perm.swap _ _ _).trans (.cons _ (hp.symm.map b))

private theorem add_cons (v : U) (l : List U) :
    ((v :: l : List U) : Multiset U) = {v} + (l : Multiset U) := rfl

private theorem ends_cons (e : U × U) (l : Wires U) :
    ends (e :: l) = e.1 :: e.2 :: ends l := rfl

variable {a M p x} {S : List V} {m : ℕ}

theorem weave_ends (hd : S.Nodup) (hp : p ∈ S) (ha : ∀ i < m, a i ∈ S ∧ p ≠ a i)
    (he : (ends (M 0)).Perm S) (b : V → U) :
    (b p :: ends (weave p a M loc m b)).Perm
      (S.map b ++ (List.range' 2 (2*m+1)).map loc) := by
  induction m generalizing b with
  | zero =>
    rw [weave,rename_ends]
    apply (List.Perm.cons _ (he.map _)).trans
    apply (replace_once hd hp _ _).trans
    simpa using (List.perm_append_comm (l₁ := [loc 2]) (l₂ := S.map b))
  | succ i ih =>
    obtain ⟨hai,hne⟩ := ha i (by omega)
    have hi := Multiset.coe_eq_coe.mpr (ih (fun j hj => ha j (by omega))
      (update b (a i) (loc (2*i+3))))
    have hz := Multiset.coe_eq_coe.mpr (replace_once hd hai b (loc (2*i+3)))
    have hr : List.range' 2 (2*(i+1)+1) =
        List.range' 2 (2*i+1) ++ [2*i+3] ++ [2*i+4] := by
      rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega,List.range'_1_concat,List.range'_1_concat]
      rw [show 2+(2*i+1)=2*i+3 by omega,show 2+(2*i+1+1)=2*i+4 by omega]
    rw [← Multiset.coe_eq_coe, weave,ends_cons,hr]
    simp only [List.map_append,List.map_singleton,add_cons,← Multiset.coe_add,
      show (([] : List U) : Multiset U) = 0 by rfl,add_zero,update_of_ne hne] at hi hz ⊢
    rw [← add_assoc, ← add_assoc, add_comm _ {loc (2*i+4)}, add_assoc,
      add_comm {b p}, add_assoc {b (a i)}, hi, ← add_assoc {b (a i)}, hz]
    ac_rfl

theorem emit_ends (hd : S.Nodup) (hp : p ∈ S) (hx : x ∈ S) (hne : p ≠ x)
    (ha : ∀ i < m, a i ∈ S ∧ p ≠ a i) (he : (ends (M 0)).Perm S) (b : V → U) :
    (ends (emit p x a M loc m b)).Perm (S.map b ++ (List.range (2*m+6)).map loc) := by
  have h := Multiset.coe_eq_coe.mpr (weave_ends loc hd hp ha he (update b x (loc (2*m+3))))
  have hz := Multiset.coe_eq_coe.mpr (replace_once hd hx b (loc (2*m+3)))
  have hr : List.range (2*m+6) =
      0 :: 1 :: (List.range' 2 (2*m+1) ++ [2*m+3] ++ [2*m+4] ++ [2*m+5]) := by
    rw [List.range_eq_range',List.range'_succ,List.range'_succ,
      List.range'_1_concat,List.range'_1_concat,List.range'_1_concat]
    simp only [zero_add]
    rw [show 1+1+(2*m+1)=2*m+3 by omega,show 1+1+(2*m+2)=2*m+4 by omega,
      show 1+1+(2*m+3)=2*m+5 by omega]
  rw [← Multiset.coe_eq_coe,emit,hr]
  simp only [ends_cons,List.map_cons,List.map_append,add_cons,← Multiset.coe_add,
    update_of_ne hne] at h hz ⊢
  rw [add_left_comm {b p} {loc (2*m+5)},add_left_comm {b p} {b x},
      add_left_comm {b p} {loc 1}, add_left_comm {b p} {loc (2*m+4)},h,
      add_left_comm {b x} {loc 1},add_left_comm {b x} {loc (2*m+4)},← add_assoc {b x},hz]
  ac_rfl

end SmithOdd.Tape
