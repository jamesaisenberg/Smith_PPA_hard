import Interface

/-! Remove the finite-index wrappers in the root path test. The emitted
matching is on natural labels, and its colors outside the declared
intervals are arbitrary. -/
namespace SmithOdd.Short.Geometry
open Hub Undirected Network Pairing OddPath Function
open _root_.SmithOdd.Tape (Fixed fixed_congr)

section
variable {n : ℕ} [NeZero n] {F : Color (Fin n)} {f g : Color ℕ}
-- The induction follows SmithOdd.HubWordExit, specialized to an open root.
private theorem update_pin {u : ℕ} (hu : u < n) (hf : ∀ i < n, F (pin n i) = f i) (c : Bool) :
    ∀ i < n, update F (pin n u) c (pin n i) = update f u c i := by
  intro i hi
  by_cases h : i = u
  · simp [h]
  · have hn : pin n i ≠ pin n u := by
      intro hh
      apply h
      simpa [pin_val hi,pin_val hu] using congrArg Fin.val hh
    rw [update_of_ne hn,update_of_ne h,hf i hi]

private theorem fixed_pin {a : ℕ → ℕ} {M : ℕ → Pairing.Wiring} {m : ℕ}
    (hm : Matches n (M 0)) (ha : ∀ i < m, a i < n)
    (hf : ∀ i < n, F (pin n i) = f i) :
    Fixed (pin n 0) (pin n ∘ a) (fun i => pins n (M i)) m F g ↔ Fixed 0 a M m f g := by
  induction m generalizing f F with
  | zero =>
    exact respects_pin hm (update_pin (NeZero.pos _) hf (g 0))
  | succ m ih =>
    rw [Fixed, Fixed, comp_apply,hf _ (ha m (by omega))]
    apply and_congr_right
    intro _
    exact ih (fun i hi => ha _ (by omega)) (update_pin (ha _ (by omega)) hf _)

def Natural (n : ℕ) (W A D : Pairing.Wiring) (j : ℕ) (loop : Bool) :=
  ∀ f g q : Color ℕ,
    Fixed 0 (Pairing.target A) (stateAt W A) A.length f g → Respects D f →
    Routed A.length j loop (f 0) g q →
    (∀ i < n, f i = q 0) ∧ (∀ i ≤ 2*A.length, g i = q 0) ∧
    ∀ i ≤ T A.length, q i = q 0

theorem natural_iff {W A D : Pairing.Wiring} (hw : Matches n W) (hl : legalWord W A = true)
    (hd : Matches n D) (j : ℕ) (loop : Bool) :
    Physical (pin n 0) (fun i => pin n (Pairing.target A i))
      (fun i => pins n (stateAt W A i)) A.length (pins n D) j loop ↔
    Natural n W A D j loop := by
  obtain ⟨hs,hc⟩ := trace_spec hw hl
  have ha : ∀ i < A.length, Pairing.target A i < n :=
    fun i hi => target_bound (hs _) (hc i hi)
  have hz : 0 < n := NeZero.pos _
  constructor
  · intro hp f g q hf hd' hq
    let F : Color (Fin n) := fun i => f i.val
    have hu : ∀ i < n, F (pin n i) = f i := fun i hi => congrArg f (pin_val hi)
    let c := col A.length F g
    have hg : ∀ i ≤ 2*A.length, (c ∘ leg A.length) i = g i := col_leg F g
    have hw' : Fixed 0 (Pairing.target A) (stateAt W A) A.length f (c ∘ leg A.length) :=
      (fixed_congr (fun _ _ => rfl) (fun i hi => (hc i hi).ne) hg).mpr hf
    have hr : Routed A.length j loop (F (pin n 0)) (c ∘ leg A.length) q := by
      rw [hu _ hz]
      exact ⟨hq.1,hq.2.1,fun i hi => (hg i hi).trans (hq.2.2.1 i hi),hq.2.2.2⟩
    obtain ⟨h,hq'⟩ := hp c ((wires_iff c).mpr
      ⟨(fixed_pin (hs 0) ha hu).mpr hw',(respects_pin hd hu).mpr hd'⟩) q hr
    have e := hq' 0 (Nat.zero_le _)
    exact ⟨fun i hi => (hu i hi).symm.trans ((h (.inl (pin n i)) _).trans e.symm),
      fun i hi => (hg i hi).symm.trans ((h _ _).trans e.symm),
      fun i hi => (hq' i hi).trans e.symm⟩
  · intro hp c hw' q hq
    let f := (c ∘ Sum.inl) ∘ pin n
    have hu : ∀ i < n, (c ∘ Sum.inl) (pin n i) = f i := fun _ _ => rfl
    obtain ⟨hf,hd'⟩ := (wires_iff c).mp hw'
    obtain ⟨hh,hg,hr⟩ := hp f _ q ((fixed_pin (hs 0) ha hu).mp hf)
      ((respects_pin hd hu).mp hd') hq
    have all : ∀ x, c x = q 0 := by
      rintro (i|i)
      · have eq : pin n i.val = i := Fin.ext (pin_val i.isLt)
        rw [← eq]
        exact hh _ i.isLt
      · have eq : leg (V := Fin n) A.length i.val = Sum.inr i := by
          simp [leg,Nat.mod_eq_of_lt i.isLt]
        rw [← eq]
        exact hg _ (Nat.le_of_lt_succ i.isLt)
    exact ⟨fun x y => (all x).trans (all y).symm,fun i hi => (hr i hi).trans (hh _ hz).symm⟩
end

variable (M : Networks) (z : Known)

theorem far {a : ℕ} {v : Move} (hv : (frame M z).Hole a v)
    (hr : v.ring = 0) (ha : a = 1) : position v = R M z := by
  have he := hv.label
  rw [ha,Frame.atCore,ite_eq_left rfl,Move.label,hr] at he
  unfold position
  have hlt := hv.free.2.1
  rw [hr] at hlt
  split at he
  · exact ((board M z).pos_ne _ _ he.symm).elim
  · have h := ((board M z).pos_eq (board M z).root hlt
      (board M z).root (frame M z).end_lt).mp he |>.2
    change v.slot = R M z - 1 at h
    have := long M z
    split <;> omega

theorem root_natural {a : ℕ} {v : Move} (hv : (frame M z).Hole a v)
    (hd : v.Valid (board M z)) (hr : v.ring = 0) (b : ℕ → Bool) :
    runPath M z a v b ↔ Natural (Slots.span M z) (Slots.input M z) (Slots.commands M z)
      (Slots.data M z (assignment M z b)) (position v) (decide (a = 1)) := by
  have h0 : assignment M z b 0 = false := by simp [assignment]
  obtain ⟨hw,hl,he,_⟩ := Slots.root_trace M z h0
  have : NeZero (Slots.span M z) := ⟨by unfold Slots.span; omega⟩
  have hlt := hd.1.2.1
  rw [hr] at hlt
  change v.slot < 2*(Slots.commands M z).length + 2 at hlt
  have ho := hd.2
  simp only [runPath,PathOK,Success]
  rw [free_iff,OddPath.path_iff,natural_iff hw hl he]
  refine and_iff_right ?_ |>.trans ?_
  · have hn := hv.free.2.2.2 hr
    have hh : position v - 1 = v.slot := by unfold position; split <;> omega
    rwa [hh]
  refine and_iff_right ?_ |>.trans (and_iff_right ?_)
  · refine ⟨?_,?_,fun _ _ => rfl⟩ <;> unfold position <;> split <;> omega
  · exact fun e => far M z hv hr (of_decide_eq_true e)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.root_natural
