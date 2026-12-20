import SmithOdd.CubeWords
import SmithOdd.CubeStartPoly

/-! Write the *entire* colored-cube representation in the paper's encoding.
All functions generating formulas below output their prefix tokens. -/
namespace SmithOdd.CubeFormula
open UL Cslib.Circuits ColoredCube ColoredBook Undirected Undirected.Book
open Turing.MultiTapeTM ComputableInPolyTime

variable (M : Books)
variable {α : Type} {enc : α ↪ List Bool} {Z : α → Known} {j : α → ℕ}
variable {i : ∀ a, Fin (width M (Z a))}

theorem boundary_poly (hz : ComputableInPolyTime Z enc encKnown)
    (hj : ComputableInPolyTime j enc encUnary) :
    PolyTokens enc (fun a => (boundaries M (Z a)).F (j a)) :=
  start_poly ((width_poly M).comp hz) (listDropWithInput ((program_poly M).comp hz) hj)

theorem transverse_poly {u : ∀ a, Option (Fin (width M (Z a)))}
    (hz : ComputableInPolyTime Z enc encKnown)
    (hu : ComputableInPolyTime (fun a => (u a).elim 0 (fun k => k.val+1)) enc encUnary) :
    PolyTokens enc (fun a => transverse (boundaries M (Z a)) (u a)) := by
  have ht := (Pairing.Script.targets_poly (program_poly M)).comp hz
  have hj : ComputableInPolyTime
      (fun a => ((schedule M (Z a)).target.symm (u a)).val) enc encUnary := by
    refine (idxOfWithInput ht (unary_to_binary.comp hu)).of_enc_eq fun a => ?_
    simp only [Function.comp_apply]
    cases he : u a <;> rfl
  exact PolyTokens.and
    (PolyTokens.clockTest (s := fun _ => none) ((width_poly M).comp hz) hj (.const 0))
    (PolyTokens.xor (boundary_poly M hz hj)
      (boundary_poly M hz (hj.unary_add' (.const 1))))

theorem tag_poly (_hz : ComputableInPolyTime Z enc encKnown) :
    PolyTokens enc (fun a => (input none : Tree (width M (Z a)))) :=
  PolyTokens.input (i := fun a => index (width M (Z a)) none) (.const 0)

theorem dir_eq {b : ℕ} {S : Schedule b} (p : Boundaries S) (c : Coord b) :
    (rep p).E (some (index b c)) = (raw p (some c)).bind (erase (index b c)) := by
  change (raw p (some ((index b).symm (index b c)))).bind _ = _
  rw [Equiv.symm_apply_apply]

theorem clock_poly (hz : ComputableInPolyTime Z enc encKnown)
    (hi : ComputableInPolyTime (fun a => (i a).val) enc encUnary) :
    PolyTokens enc (fun a => (construct M (Z a)).E
      (some (index _ (some (.inl (i a)))))) := by
  simp only [construct,dir_eq]
  have hs := hi.unary_add' (.const 1)
  have h := PolyTokens.and (tag_poly M hz) (PolyTokens.and (boundary_poly M hz hs)
    (PolyTokens.clockTest (s := fun a => some (i a)) ((width_poly M).comp hz) hi hs))
  exact PolyTokens.erase (i := fun a => index _ (some (.inl (i a)))) h hs

theorem data_poly (hz : ComputableInPolyTime Z enc encKnown)
    (hi : ComputableInPolyTime (fun a => (i a).val) enc encUnary) :
    PolyTokens enc (fun a => (construct M (Z a)).E
      (some (index _ (some (.inr (i a)))))) := by
  simp only [construct,dir_eq]
  have h := PolyTokens.and (tag_poly M hz)
    (transverse_poly M (u := fun a => some (i a)) hz (hi.unary_add' (.const 1)))
  exact PolyTokens.erase (i := fun a => index _ (some (.inr (i a)))) h
    ((((width_poly M).comp hz).unary_add' hi).unary_add' (.const 1))

theorem tag_dir_poly : PolyTokens encKnown
    (fun z => (construct M z).E (some (index (width M z) none))) := by
  simp only [construct,dir_eq]
  exact PolyTokens.erase (i := fun z => index (width M z) none)
    (PolyTokens.and (tag_poly M .id') (PolyTokens.const (.const false))) (.const 0)

theorem mark_poly : PolyTokens encKnown (fun z => (construct M z).E none) :=
  PolyTokens.and (tag_poly M .id') (transverse_poly M (u := fun _ => none) .id' (.const 0))

/-- A total extension for the mapper on natural numbers. The extra case
is unreachable when enumerating the coordinates of the constructed cube. -/
def position (z : Known) (k : ℕ) : Fin (width M z) :=
  if h : k < width M z then ⟨k,h⟩ else ⟨0,lt_of_lt_of_le (by decide : 0 < 3) (width_ge M z)⟩

theorem pos_poly : ComputableInPolyTime (fun p : Known × ℕ => (position M p.1 p.2).val)
    (encProd encKnown encUnary) encUnary := by
  have hi := ComputableInPolyTime.snd encKnown encUnary
  have hw := (width_poly M).comp (ComputableInPolyTime.fst encKnown encUnary)
  refine (ite_decide (hi.unary_lt' hw) hi (.const 0)).of_enc_eq fun p => ?_
  simp only [position,Function.comp_apply]
  split_ifs <;> rfl

theorem enumerate {β : Type} {encB : β ↪ List Bool} {f : ∀ z, Fin (width M z) → β}
    (hf : ComputableInPolyTime (fun p : Known × ℕ => f p.1 (position M p.1 p.2))
      (encProd encKnown encUnary) encB) :
    ComputableInPolyTime (fun z => List.ofFn (f z)) encKnown (encList encB) := by
  have h := mapWithInput (f := fun z k => f z (position M z k))
    (ComputableInPolyTime.range.comp (width_poly M)) hf
  refine h.of_enc_eq fun z => congrArg (encList encB) ?_
  apply List.ext_getElem
  · simp
  intro k h₁ h₂
  have hk : k < width M z := by simpa using h₁
  simp only [Function.comp_apply,List.getElem_map,List.getElem_range,List.getElem_ofFn,
    position,dite_eq_left hk]

theorem directions {β : Type} {encB : β ↪ List Bool}
    {f : ∀ z, Fin (dim (width M z)) → β}
    (ht : ComputableInPolyTime (fun z => f z (index _ none)) encKnown encB)
    (hc : ComputableInPolyTime (fun p : Known × ℕ =>
      f p.1 (index _ (some (.inl (position M p.1 p.2))))) (encProd encKnown encUnary) encB)
    (hd : ComputableInPolyTime (fun p : Known × ℕ =>
      f p.1 (index _ (some (.inr (position M p.1 p.2))))) (encProd encKnown encUnary) encB) :
    ComputableInPolyTime (fun z => List.ofFn (f z)) encKnown (encList encB) := by
  simp only [ofFn_coords]
  exact (ComputableInPolyTime.cons encB).comp (ht.prod ((listAppend encB).comp
    ((enumerate M (f := fun z k => f z (index _ (some (.inl k)))) hc).prod
      (enumerate M (f := fun z k => f z (index _ (some (.inr k)))) hd))))

theorem colors_poly : ComputableInPolyTime
    (fun z => List.ofFn fun i => (construct M z).d (some i)) encKnown (encList encF22) := by
  apply directions M (f := fun z i => (construct M z).d (some i))
  · exact .const (palette 2)
  · have he := ((unary_to_binary.comp (pos_poly M)).binary_mod' (.const 2)).decide_eq' (.const 0)
    refine (ite_decide (encB := encF22) he (.const (palette 0)) (.const (palette 1))).of_enc_eq fun p => ?_
    change encF22 (palette (color (some ((index _).symm (index _ _))))) = _
    rw [Equiv.symm_apply_apply]
    simp only [color,Function.comp_apply]
    have h := Nat.mod_lt (position M p.1 p.2).val (by decide : 0 < 2)
    split
    · congr 2
      apply Fin.ext
      assumption
    · congr 2
      apply Fin.ext
      simp only [Fin.val_one]
      omega
  · refine (ComputableInPolyTime.const (encOut := encF22) (palette 2)).of_enc_eq fun p => ?_
    change encF22 (palette (color (some ((index _).symm (index _ _))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem asBits {n : α → ℕ} {F : ∀ x, BooleanFormula (n x)} (h : PolyTokens enc F) :
    ComputableInPolyTime (fun x => encBooleanFormula (n x) (F x)) enc encBits :=
  h.of_enc_eq fun _ => rfl

theorem formulas_poly : ComputableInPolyTime
    (fun z => List.ofFn fun i => encBooleanFormula (construct M z).n ((construct M z).E (some i)))
      encKnown (encList encBits) := by
  exact directions M (f := fun z i =>
    encBooleanFormula (construct M z).n ((construct M z).E (some i)))
    (asBits (tag_dir_poly M))
    (asBits (clock_poly M (Z := @Prod.fst Known ℕ) (i := fun p => position M p.1 p.2) (.fst _ _) (pos_poly M)))
    (asBits (data_poly M (Z := @Prod.fst Known ℕ) (i := fun p => position M p.1 p.2) (.fst _ _) (pos_poly M)))

theorem construct_poly : ComputableInPolyTime (construct M) encKnown encColoredCubeRepresentation := by
  have h := width_poly M
  have hn := (h.unary_add' h).unary_add' (.const 1)
  have hc := (colors_poly M).prod (.const (encOut := encF22) (palette 2))
  have he := (formulas_poly M).prod (asBits (mark_poly M))
  exact (hn.prod (hc.prod he)).of_enc_eq fun _ => rfl

end SmithOdd.CubeFormula
