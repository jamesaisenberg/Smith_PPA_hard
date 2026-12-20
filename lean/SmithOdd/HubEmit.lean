module
public import SmithOdd.Weave
public import SmithOdd.HubProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Emit a ring program under the Frontier encodings. Scanning the suffix
of the command list for each endpoint computes the same substitutions as
the recursive weaving procedure. -/
@[expose] public section
namespace SmithOdd.Tape

open Network Function Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Hub

section
variable (p x : ℕ) (a : ℕ → ℕ) (M : ℕ → Wires ℕ) (loc : ℕ → ℕ)

/-- The first occurrence at or after l is the last write to y in
the descending loop. A missing occurrence leaves the initial name. -/
def binding (m l : ℕ) (b : ℕ → ℕ) (y : ℕ) :=
  (((List.range m).filter (fun i => !(decide (i < l)) && decide (a i = y))).map
    (fun i => loc (2*i+3))).getD 0 (b y)

theorem binding_next {l m : ℕ} (hl : l ≤ m) (b : ℕ → ℕ) (y : ℕ) :
    binding a loc (m+1) l b y = binding a loc m l (update b (a m) (loc (2*m+3))) y := by
  unfold binding
  rw [List.range_succ,List.filter_append,List.map_append]
  have hn := Nat.not_lt_of_ge hl
  by_cases he : a m = y
  · simp only [List.filter_cons,hn,decide_false,Bool.not_false,he,decide_true,
      Bool.and_self,ite_true,List.filter_nil,List.map_cons,List.map_nil,update_self]
    cases (List.map _ (List.filter _ (List.range m))) <;> rfl
  · simp [he,Ne.symm he]

theorem binding_last (m : ℕ) (b : ℕ → ℕ) (y : ℕ) :
    binding a loc (m+1) (m+1) b y = b y := by
  have he : (List.range (m+1)).filter
      (fun i => !(decide (i < m+1)) && decide (a i = y)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi; simp [List.mem_range.mp hi]
  unfold binding
  rw [he]; rfl

/-- Evaluate the substitution for each emitted edge independently. -/
def scan (m : ℕ) (b : ℕ → ℕ) : Wires ℕ :=
  (List.range m).reverse.map
    (fun i => (binding a loc m (i+1) b (a i),loc (2*i+4))) ++
  rename (update (binding a loc m 0 b) p (loc 2)) (M 0)

theorem scan_eq (m : ℕ) (b : ℕ → ℕ) :
    scan p a M loc m b = weave p a M loc m b := by
  induction m generalizing b with
  | zero =>
    have he : binding a loc 0 0 b = b := by funext y; simp [binding]
    simp [scan,he,weave]
  | succ m ih =>
    have hm := ih (update b (a m) (loc (2*m+3)))
    unfold scan at hm ⊢
    rw [weave,← hm,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.map_cons,List.cons_append,binding_last]
    have he : binding a loc (m+1) 0 b =
        binding a loc m 0 (update b (a m) (loc (2*m+3))) :=
      funext (binding_next a loc (Nat.zero_le m) b)
    rw [he]
    congr 2
    apply List.map_congr_left
    intro i hi
    have hlt := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [binding_next a loc hlt b]

end

/-- Joint access to a collection of natural number labels. -/
abbrev Names {α : Type} (enc : α ↪ List Bool) (f : α → ℕ → ℕ) :=
  ComputableInPolyTime (fun z : α × ℕ => f z.1 z.2) (encProd enc encNat) encNat

variable {α β : Type} {enc : α ↪ List Bool} {src : β ↪ List Bool}

theorem lookup {f : α → ℕ → ℕ} {x : β → α} {i : β → ℕ}
    (hf : Names enc f) (hx : ComputableInPolyTime x src enc)
    (hi : ComputableInPolyTime i src encNat) :
    ComputableInPolyTime (fun z => f (x z) (i z)) src encNat := hf.comp (hx.prod hi)

theorem updated {b : α → ℕ → ℕ} {x v : α → ℕ} (hb : Names enc b)
    (hx : ComputableInPolyTime x enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    Names enc (fun z => update (b z) (x z) (v z)) := by
  have hp := ComputableInPolyTime.fst enc encNat
  have hi := ComputableInPolyTime.snd enc encNat
  have he (z : α × ℕ) : update (b z.1) (x z.1) (v z.1) z.2 =
      if z.2 = x z.1 then v z.1 else b z.1 z.2 := by
    split <;> simp_all
  unfold Names
  simp_rw [he]
  exact ite_decide (hi.decide_eq' (hx.comp hp)) (hv.comp hp) hb

theorem enumerate {m : α → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => List.range (m x)) enc (encList encNat) := by
  simpa [Function.comp_def] using (ComputableInPolyTime.map unary_to_binary).comp
    (ComputableInPolyTime.range.comp hm)

theorem index_at {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) (k : ℕ) :
    ComputableInPolyTime (fun x => 2*n x+k) enc encNat :=
  ((ComputableInPolyTime.const 2).binary_mul' hn).binary_add' (.const k)

theorem binding_poly {a loc b : α → ℕ → ℕ} {m : α → ℕ} {x : β → α} {l y : β → ℕ}
    (ha : Names enc a) (hloc : Names enc loc) (hb : Names enc b)
    (hm : ComputableInPolyTime m enc encUnary) (hx : ComputableInPolyTime x src enc)
    (hl : ComputableInPolyTime l src encNat) (hy : ComputableInPolyTime y src encNat) :
    ComputableInPolyTime
      (fun z => binding (a (x z)) (loc (x z)) (m (x z)) (l z) (b (x z)) (y z)) src encNat := by
  have hp := ComputableInPolyTime.fst src encNat
  have hi := ComputableInPolyTime.snd src encNat
  have ht : ComputableInPolyTime (fun z : β × ℕ =>
      !(decide (z.2 < l z.1)) && decide (a (x z.1) z.2 = y z.1))
      (encProd src encNat) encBool := by
    exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => !p.1 && p.2)
      (encIn := encProd encBool encBool) (encOut := encBool)).comp
      ((hi.binary_lt' (hl.comp hp)).prod
        ((lookup ha (hx.comp hp) hi).decide_eq' (hy.comp hp)))
  unfold binding
  refine listGetD_dyn (mapWithInput (filterWithInput ((enumerate hm).comp hx) ht) ?_)
    (.const 0) (lookup hb hx hy)
  exact lookup hloc (hx.comp hp) (index_at hi 3)

theorem rename_poly {b : α → ℕ → ℕ} {W : α → Wires ℕ}
    (hb : Names enc b) (hw : ComputableInPolyTime W enc encEdgeList) :
    ComputableInPolyTime (fun x => rename (b x) (W x)) enc encEdgeList := by
  have hx := ComputableInPolyTime.fst enc encPair
  have he := ComputableInPolyTime.snd enc encPair
  unfold rename
  exact mapWithInput hw ((lookup hb hx he.fst').prod (lookup hb hx he.snd'))

theorem weave_poly {p m : α → ℕ} {a loc b : α → ℕ → ℕ} {M : α → ℕ → Wires ℕ}
    (hp : ComputableInPolyTime p enc encNat) (ha : Names enc a)
    (hM : ComputableInPolyTime (fun x => M x 0) enc encEdgeList)
    (hloc : Names enc loc) (hm : ComputableInPolyTime m enc encUnary) (hb : Names enc b) :
    ComputableInPolyTime (fun x => weave (p x) (a x) (M x) (loc x) (m x) (b x))
      enc encEdgeList := by
  simp only [← scan_eq]
  have hx := ComputableInPolyTime.fst enc encNat
  have hi := ComputableInPolyTime.snd enc encNat
  have hd : Names enc (fun z => binding (a z) (loc z) (m z) 0 (b z)) :=
    binding_poly ha hloc hb hm hx (.const 0) hi
  have hr := updated hd hp (lookup hloc .id' (.const 2))
  have hs : ComputableInPolyTime (fun x => (List.range (m x)).reverse) enc (encList encNat) := by
    have ht := enumerate hm
    fun_prop
  unfold scan
  refine ComputableInPolyTime.listAppend' (mapWithInput hs ?_) (rename_poly hr hM)
  exact (binding_poly ha hloc hb hm hx (hi.binary_add' (.const 1)) ha).prod
    (lookup hloc hx (index_at hi 4))

theorem emit_poly {p x m : α → ℕ} {a loc b : α → ℕ → ℕ} {M : α → ℕ → Wires ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hx : ComputableInPolyTime x enc encNat)
    (ha : Names enc a) (hM : ComputableInPolyTime (fun z => M z 0) enc encEdgeList)
    (hloc : Names enc loc) (hm : ComputableInPolyTime m enc encUnary) (hb : Names enc b) :
    ComputableInPolyTime (fun z => emit (p z) (x z) (a z) (M z) (loc z) (m z) (b z))
      enc encEdgeList := by
  have hn := unary_to_binary.comp hm
  have hu := updated hb hx (lookup hloc .id' (index_at hn 3))
  have hw := weave_poly (M := M) hp ha hM hloc hm hu
  have h0 := (lookup hloc .id' (.const 0)).prod (lookup hb .id' hp)
  have h1 := (lookup hloc .id' (index_at hn 5)).prod (lookup hb .id' hx)
  have h2 := (lookup hloc .id' (.const 1)).prod (lookup hloc .id' (index_at hn 4))
  unfold emit
  fun_prop

end SmithOdd.Tape
