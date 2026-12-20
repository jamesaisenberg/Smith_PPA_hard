import SmithOdd.CubeBookFormula

/-! Polynomial-time generation of the prefix token lists in Definition 4.0.
Each conjunction over a list can be emitted by a single flatMap, followed
by the terminal true constant. All wire indices in the program are binary. -/
namespace SmithOdd.CubeFormula

open UL Cslib.Circuits Pairing.Block Pairing.Script
open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {n : α → ℕ}

/-- The variable count may depend on the instance. Only the emitted tokens
are used in the machine's output encoding. -/
abbrev PolyTokens (enc : α ↪ List Bool) {n : α → ℕ} (F : ∀ a, BooleanFormula (n a)) :=
  ComputableInPolyTime (fun a => encodeBooleanFormulaTokens (n a) (F a)) enc (encList encBits)

namespace PolyTokens

variable {F G : ∀ a, BooleanFormula (n a)}

theorem and (hf : PolyTokens enc F) (hg : PolyTokens enc G) :
    PolyTokens enc (fun a => (F a).and (G a)) :=
  (ComputableInPolyTime.cons encBits).comp
    ((ComputableInPolyTime.const [true,true,false]).prod (listAppend' hf hg))

theorem or (hf : PolyTokens enc F) (hg : PolyTokens enc G) :
    PolyTokens enc (fun a => (F a).or (G a)) :=
  (ComputableInPolyTime.cons encBits).comp
    ((ComputableInPolyTime.const [true,true,true]).prod (listAppend' hf hg))

theorem not (hf : PolyTokens enc F) : PolyTokens enc (fun a => (F a).not) :=
  (ComputableInPolyTime.cons encBits).comp
    ((ComputableInPolyTime.const [true,false,true]).prod hf)

theorem xor (hf : PolyTokens enc F) (hg : PolyTokens enc G) :
    PolyTokens enc (fun a => (F a).xor (G a)) :=
  or (and hf (not hg)) (and (not hf) hg)

theorem const {c : α → Bool} (hc : ComputableInPolyTime c enc encBool) :
    PolyTokens enc (n := n) (fun a => Formula.const (c a)) :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encList encBits)
    (fun d => [[true,false,false,d]])).comp hc

theorem input_tokens {i : α → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => [false :: encNat (i a)]) enc (encList encBits) :=
  (ComputableInPolyTime.cons encBits).comp
    ((bitsCons (.const false) (hi.of_enc_eq (fun _ => rfl))).prod (.const []))

theorem input {i : ∀ a, Fin (n a)}
    (hi : ComputableInPolyTime (fun a => (i a).val) enc encUnary) :
    PolyTokens enc (fun a => Formula.input (i a)) :=
  input_tokens (unary_to_binary.comp hi)

theorem ite {c : α → Bool} (hc : ComputableInPolyTime c enc encBool)
    (hf : PolyTokens enc F) (hg : PolyTokens enc G) :
    PolyTokens enc (fun a => if c a then F a else G a) := by
  refine (ite' hc hf hg).of_enc_eq fun a => ?_
  simp only; split <;> rfl

theorem ite_decide {p : α → Prop} [∀ a, Decidable (p a)]
    (hp : ComputableInPolyTime (fun a => decide (p a)) enc encBool)
    (hf : PolyTokens enc F) (hg : PolyTokens enc G) :
    PolyTokens enc (fun a => if p a then F a else G a) := by
  refine (ComputableInPolyTime.ite_decide hp hf hg).of_enc_eq fun a => ?_
  simp only; split <;> rfl

theorem tokens_allOf {m : ℕ} (f : β → BooleanFormula m) (l : List β) :
    encodeBooleanFormulaTokens m (CubeFormula.allOf f l) =
      l.flatMap (fun j => [true,true,false] :: encodeBooleanFormulaTokens m (f j)) ++
        [[true,false,false,true]] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change [true,true,false] :: (encodeBooleanFormulaTokens m (f i) ++
      encodeBooleanFormulaTokens m (CubeFormula.allOf f l)) = _
    rw [ih]
    simp only [List.flatMap_cons,List.cons_append,List.append_assoc]

theorem allOf {f : ∀ a, β → BooleanFormula (n a)} {l : α → List β}
    (hl : ComputableInPolyTime l enc (encList encB))
    (hf : PolyTokens (encProd enc encB) (fun p => f p.1 p.2)) :
    PolyTokens enc (fun a => CubeFormula.allOf (f a) (l a)) := by
  unfold PolyTokens
  simp only [tokens_allOf]
  apply listAppend' _ (.const _)
  apply flatMapWithInput hl
  exact (ComputableInPolyTime.cons encBits).comp
    ((ComputableInPolyTime.const [true,true,false]).prod hf)

theorem allOf_map {f : ∀ a, β → BooleanFormula (n a)} {l : α → List β}
    {γ : α → Type} {g : ∀ a, γ a → BooleanFormula (n a)} {r : ∀ a, List (γ a)}
    (hl : ComputableInPolyTime l enc (encList encB))
    (hf : PolyTokens (encProd enc encB) (fun p => f p.1 p.2))
    (he : ∀ a, (l a).map (f a) = (r a).map (g a)) :
    PolyTokens enc (fun a => CubeFormula.allOf (g a) (r a)) := by
  refine (allOf hl hf (f := f)).of_enc_eq fun a => ?_
  simp only [tokens_allOf]
  have h := congrArg (List.flatMap (fun F => [true,true,false] ::
    encodeBooleanFormulaTokens (n a) F)) (he a)
  simp only [List.flatMap_map] at h
  rw [h]

end PolyTokens

variable {b : α → ℕ}

theorem wire_poly {i : α → ℕ} (hb : ComputableInPolyTime b enc encUnary)
    (hi : ComputableInPolyTime i enc encNat) :
    PolyTokens enc (fun a => wire (b a) (i a)) := by
  have h := unary_to_binary.comp hb
  have hzero : ComputableInPolyTime (fun _ : α => [[true,false,false,false]]) enc
      (encList encBits) := .const _
  refine (ite_decide ((hi.binary_sub' (.const 1)).binary_lt' h)
    (ite_decide (hi.decide_eq' (.const 0)) hzero
      (PolyTokens.input_tokens ((h.binary_add' (hi.binary_sub' (.const 1))).binary_add' (.const 1))))
    hzero).of_enc_eq fun a => ?_
  simp only [wire,Function.comp_apply]
  split_ifs <;> rfl

theorem literal_poly {l : α → Lit} (hb : ComputableInPolyTime b enc encUnary)
    (hl : ComputableInPolyTime l enc encLit) :
    PolyTokens enc (fun a => literal (b a) (l a)) := by
  have hw := wire_poly hb hl.fst'
  exact PolyTokens.ite hl.snd' (PolyTokens.not hw) hw

theorem block_poly {c : α → Spec} {s : α → Bool} (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encSpec) (hs : ComputableInPolyTime s enc encBool) :
    PolyTokens enc (fun a => block (b a) (c a) (s a)) := by
  have hx := literal_poly hb hc.snd'.fst'
  have hy := literal_poly hb hc.snd'.snd'.fst'
  have hz := literal_poly hb hc.snd'.snd'.snd'
  have ha := PolyTokens.and (PolyTokens.and (PolyTokens.const hs) hx) hy
  have hn := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun d => !d)).comp hs
  exact PolyTokens.ite hc.fst'.fst'
    (PolyTokens.ite hc.fst'.snd' (PolyTokens.const hn) (PolyTokens.not (PolyTokens.xor hz ha)))
    (PolyTokens.not (PolyTokens.and ha hz))

theorem start_poly {l : α → List Step} (hb : ComputableInPolyTime b enc encUnary)
    (hl : ComputableInPolyTime l enc encSteps) :
    PolyTokens enc (fun a => start (b a) (l a)) := by
  have h (m : ℕ) (xs : List Step) :
      start m xs = if xs.length = 0 then .const false else
        (allOf (fun s => block m s true) (guard (xs.getD 0 blank))).and
          (block m (op (xs.getD 0 blank)) (reverse (xs.getD 0 blank))) := by
    cases xs <;> rfl
  simp_rw [h]
  have ht := listGetDWithInput hl (.const 0) blank
  apply PolyTokens.ite_decide (((length_list encStep).comp hl).decide_eq' (.const 0))
    (PolyTokens.const (.const false))
  apply PolyTokens.and
  · apply PolyTokens.allOf ht.snd'.fst'
    exact block_poly (hb.comp (.fst _ _)) (.snd _ _) (.const true)
  exact block_poly hb ht.snd'.snd'.fst' ht.snd'.snd'.snd'

namespace PolyTokens

/-- Deleting an input coordinate is a tokenwise substitution, because all
non-input tokens start with true. -/
def eraseToken (i : ℕ) (t : List Bool) :=
  if t = false :: encNat i then [true,false,false,false] else t

theorem tokens_erase {m : ℕ} (i : Fin m) (f : BooleanFormula m) :
    encodeBooleanFormulaTokens m (f.bind (CubeFormula.erase i)) =
      (encodeBooleanFormulaTokens m f).map (eraseToken i.val) := by
  induction f with
  | input j =>
    rw [Formula.input_bind, CubeFormula.erase]
    by_cases h : j = i
    · simp [h,Formula.const,encodeBooleanFormulaTokens,eraseToken]
    simp [h,encodeBooleanFormulaTokens,eraseToken,Fin.val_inj]
  | gate op args ih =>
    rw [Formula.gate_bind]
    cases op <;> simp [encodeBooleanFormulaTokens,ih,eraseToken]

theorem erase {F : ∀ a, BooleanFormula (n a)} {i : ∀ a, Fin (n a)}
    (hf : PolyTokens enc F) (hi : ComputableInPolyTime (fun a => (i a).val) enc encUnary) :
    PolyTokens enc (fun a => (F a).bind (CubeFormula.erase (i a))) := by
  unfold PolyTokens
  simp only [tokens_erase]
  apply mapWithInput hf
  have h := (unary_to_binary.comp hi).comp (ComputableInPolyTime.fst enc encBits)
  have ht := ComputableInPolyTime.snd enc encBits
  have hv : ComputableInPolyTime (fun p : α × List Bool => encNat (i p.1).val)
      (encProd enc encBits) encBits := h.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite_decide (ht.decide_eq' (bitsCons (.const false) hv)) (.const _) ht

def clockWire (m i : ℕ) : Tree m :=
  if h : i < m then CubeFormula.input (some (.inl ⟨i,h⟩)) else .const false

theorem clockWire_poly {i : α → ℕ} (hb : ComputableInPolyTime b enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    PolyTokens enc (fun a => clockWire (b a) (i a)) := by
  refine (ComputableInPolyTime.ite_decide (hi.unary_lt' hb)
    (input_tokens (unary_to_binary.comp (hi.unary_add' (.const 1))))
    (.const [[true,false,false,false]])).of_enc_eq fun a => ?_
  simp only [clockWire,Function.comp_apply]
  split_ifs <;> rfl

theorem clockTest {j : α → ℕ} {s : ∀ a, Option (Fin (b a))}
    (hb : ComputableInPolyTime b enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hs : ComputableInPolyTime (fun a => (s a).elim 0 (fun k => k.val+1)) enc encUnary) :
    PolyTokens enc (fun a => CubeFormula.clockTest (b a) (j a) (s a)) := by
  let f := fun (a : α) (k : ℕ) =>
    if k+1 = (s a).elim 0 (fun i => i.val+1) then (Formula.const true : Tree (b a))
    else if k < j a then clockWire (b a) k else (clockWire (b a) k).not
  unfold CubeFormula.clockTest
  apply allOf_map (f := f) (ComputableInPolyTime.range.comp hb)
  · have hk := ComputableInPolyTime.snd enc encUnary
    have ha := ComputableInPolyTime.fst enc encUnary
    have hw := clockWire_poly (hb.comp ha) hk
    exact ite_decide ((hk.unary_add' (.const 1)).decide_eq' (hs.comp ha))
      (const (.const true)) (ite_decide (hk.unary_lt' (hj.comp ha)) hw (not hw))
  intro a
  refine List.ext_getElem (by simp) ?_
  intro i h h'
  have hi : i < b a := by simpa using h
  have he (k : Fin (b a)) (s : Option (Fin (b a))) :
      some k = s ↔ k.val+1 = s.elim 0 (fun t => t.val+1) := by
    cases s <;> simp [Option.elim,Fin.ext_iff]
  simp only [Function.comp_apply,List.getElem_map,List.getElem_range,List.getElem_finRange,
    f,clockWire,dite_eq_left hi,he,Fin.val_cast]
  rfl

end PolyTokens

end SmithOdd.CubeFormula
