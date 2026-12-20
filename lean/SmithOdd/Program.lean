module
public import SmithOdd.Weave
public import Mathlib.Data.Fintype.Sum

/-! An entire compiled matching program in an arbitrary exterior.
Connectivity includes every vertex of the emitted wiring, and the physical
exit uses the two unsuppressed ring paths. -/
@[expose] public section
namespace SmithOdd.Tape
open Network

variable {V : Type} [DecidableEq V] {p x : V} {a : ℕ → V} {M : ℕ → Wires V}
  {start finish : Wires V} {m k : ℕ}

abbrev Site (V : Type) (m : ℕ) := V ⊕ Fin (2*m+6)

def atLeg (m : ℕ) (i : ℕ) : Site V m :=
  .inr ⟨i % (2*m+6), Nat.mod_lt _ (by omega)⟩

def coloring (m : ℕ) (f : Color V) (g : Color ℕ) : Color (Site V m) :=
  Sum.elim f fun i => g i.val

omit [DecidableEq V] in
theorem coloring_leg (f : Color V) (g : Color ℕ) (i : ℕ) (hi : i < 2*m+6) :
    coloring m f g (atLeg m i) = g i := by simp [coloring,atLeg,Nat.mod_eq_of_lt hi]

def exterior (p x : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ) (E : Wires V) :
    Wires (Site V m) :=
  emit p x a M (atLeg m) m Sum.inl ++ rename Sum.inl E

theorem closed_congr {g g' : Color ℕ} {f : Color V} (ha : ∀ i < m, p ≠ a i)
    (h : ∀ i < 2*m+6, g i = g' i) :
    Closed p x a M m f g ↔ Closed p x a M m f g' := by
  unfold Closed
  rw [h 0 (by omega),h (2*m+5) (by omega),h 1 (by omega),
    h (2*m+4) (by omega),h (2*m+3) (by omega),
    fixed_congr (g := body g) (g' := body g') (fun _ _ => rfl) ha
      (fun i hi => h (i+2) (by omega))]

theorem Program.pass_iff (w : Program p x a m M start finish) (hk : k ≤ m+3) (E : Wires V) :
    Ring.Pass (2*m+6) (atLeg m) (exterior p x a M m E) (Ring.row (2*m+6) (2*k)) ↔
      Joined (atRow M start finish m k ++ E) := by
  have ha : ∀ i < m, p ≠ a i := fun i hi => (w.middle i hi).ne
  simp only [Ring.Pass,exterior,respects_append,emit_iff,rename_respects,Joined]
  constructor
  · intro h f hf
    obtain ⟨g,hw,hg⟩ := (w.realizes_row hk).1.mp hf.1
    let c := coloring m f g
    have he : ∀ i < 2*m+6, (c ∘ atLeg m) i = g i := coloring_leg f g
    have hc := h c ⟨(closed_congr ha he).mpr hw,hf.2⟩
    have hr : Ring.Uniform (2*m+6) (atLeg m) (Ring.row (2*m+6) (2*k)) c := by
      intro i j hij hj hrow
      exact (he i (by omega)).trans ((hg i j hij hj hrow).trans (he j hj).symm)
    exact fun u v => hc hr (.inl u) (.inl v)
  · rintro h c ⟨hw,he⟩ hr
    have hs := w.realizes_row (f := c ∘ Sum.inl) hk
    have hf := h _ ⟨hs.1.mpr ⟨c ∘ atLeg m,hw,hr⟩,he⟩
    have hg := hs.2 _ _ hw hr (fun v => hf v p)
    have hu : ∀ v, c v = c (.inl p) := by
      rintro (v|⟨i,hi⟩)
      · exact hf v p
      · simpa [atLeg,Nat.mod_eq_of_lt hi] using hg i hi
    exact fun u v => (hu u).trans (hu v).symm

variable [Fintype V] {E : Wires V}

noncomputable abbrev allSites (V : Type) [Fintype V] := (Finset.univ : Finset V).toList
def Perfect (E : Wires V) := (ends E).Perm (allSites V)

omit [DecidableEq V] in
theorem sites (m : ℕ) :
    ((allSites V).map Sum.inl ++ (List.range (2*m+6)).map (atLeg m)).Perm
      (allSites (Site V m)) := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · rintro (v|⟨i,hi⟩)
    · simp [allSites]
    · apply iff_of_true _ (by simp)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi, by
        simp [atLeg,Nat.mod_eq_of_lt hi]⟩)
  · apply List.nodup_append.mpr
    refine ⟨List.Nodup.map Sum.inl_injective (Finset.nodup_toList _),
      List.Nodup.map_on ?_ List.nodup_range,?_⟩
    · intro i hi j hj h
      simpa [atLeg,Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt
        (List.mem_range.mp hj)] using h
    · intro u hu v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      simp [atLeg]

theorem Program.context (w : Program p x a m M start finish)
    (hp : Perfect (M 0)) (he : Perfect E) :
    Ring.Context (2*m+6) (atLeg m) (exterior p x a M m E) := by
  have ha : ∀ i < m, a i ∈ allSites V ∧ p ≠ a i :=
    fun i hi => ⟨by simp [allSites],(w.middle i hi).ne⟩
  have hw := emit_ends (atLeg m) (Finset.nodup_toList _) (by simp)
    (by simp) w.first.ne ha hp Sum.inl
  have hE : (ends (rename (Sum.inl : V → Site V m) E)).Perm
      ((allSites V).map Sum.inl) := by rw [rename_ends]; exact he.map _
  unfold Ring.Context exterior
  change (ends (_ ++ _) ++ _).Perm _
  rw [show ∀ a b : Wires (Site V m), ends (a ++ b) = ends a ++ ends b
    from fun _ _ => List.flatMap_append,List.append_assoc]
  exact ((hw.trans (sites m)).append ((hE.append_right _).trans (sites m)))

/-- The physical exit at odd position 2k+1 succeeds exactly when the
original word changes acceptance there. The extra final exit never succeeds. -/
theorem Program.physical_iff (w : Program p x a m M start finish)
    (hp : Perfect (M 0)) (he : Perfect E) (hk : k ≤ m+2) :
    Ring.Physical (2*m+6) (2*k+1) (atLeg m) (exterior p x a M m E) ↔
      ¬ (Joined (atRow M start finish m k ++ E) ↔
          Joined (atRow M start finish m (k+1) ++ E)) := by
  rw [Ring.physical_xor (by omega) (by omega) (by omega) (by omega) (w.context hp he),
    Nat.add_sub_cancel,show 2*k+1+1 = 2*(k+1) by omega,
    w.pass_iff (by omega),w.pass_iff (by omega)]

theorem Program.no_extra_exit (w : Program p x a m M start finish)
    (hp : Perfect (M 0)) (he : Perfect E) :
    ¬ Ring.Physical (2*m+6) (2*m+5) (atLeg m) (exterior p x a M m E) := by
  rw [show 2*m+5 = 2*(m+2)+1 by omega, w.physical_iff hp he le_rfl]
  simp [atRow]

end SmithOdd.Tape
