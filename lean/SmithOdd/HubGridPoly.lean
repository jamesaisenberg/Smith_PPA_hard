module
public import SmithOdd.HubCompiled
public import SmithOdd.BlockPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Polynomial-time evaluation of the physical row, target, placement
and readback functions. Only block counts and list indices need unary
encoding. Arbitrarily large target names are allowed. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

open Network Tape Hub Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {N i j x : α → ℕ} {m t : α → Keys}
    {Q : α → List Event} {A : α → Block.ArraySpec} {r : α → Rows}

theorem width_poly (hn : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun z => width (N z)) enc encNat :=
  (ComputableInPolyTime.const 4).binary_add'
    ((ComputableInPolyTime.const 24).binary_mul' (unary_to_binary.comp hn))

theorem initial_poly (hn : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun z => initial (N z)) enc encEdgeList := by
  have hu := (ComputableInPolyTime.const 2).unary_add'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 12).prod hn))
  have hi := (ComputableInPolyTime.const 2).binary_mul' (.snd enc encNat)
  exact mapWithInput (Tape.enumerate hu) (hi.prod (hi.binary_add' (.const 1)))

theorem left_poly (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun z => left (i z)) enc encNat :=
  (ComputableInPolyTime.const 2).binary_add' ((ComputableInPolyTime.const 24).binary_mul' hi)

theorem address_poly : AddressPoly enc (fun _ => address) := by
  have h := left_poly (.snd enc encNat)
  exact h.prod (h.binary_add' (.const 24))

theorem hidden_poly (ht : ComputableInPolyTime t enc encKeys) :
    ComputableInPolyTime (fun z => hiddenIds (t z)) enc encKeys := by
  unfold hiddenIds
  apply filterWithInput ht
  fun_prop

theorem key_poly (hm : ComputableInPolyTime m enc encKeys)
    (ht : ComputableInPolyTime t enc encKeys) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun z => key (m z) (t z) (i z)) enc encNat :=
  ite_decide (hi.decide_eq' (.const 0)) (.const 0) (listGetDWithInput hm (idxOfWithInput ht hi) 0)

theorem children_poly (hm : ComputableInPolyTime m enc encKeys)
    (ht : ComputableInPolyTime t enc encKeys) :
    ComputableInPolyTime (fun z => children (m z) (t z)) enc encKeys :=
  mapWithInput (hidden_poly ht)
    (key_poly (hm.comp (.fst _ _)) (ht.comp (.fst _ _)) (.snd _ _))

theorem recover_poly {l : α → List Bool} (ht : ComputableInPolyTime t enc encKeys)
    (hl : ComputableInPolyTime l enc (encList encBool)) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun z => recover (t z) (l z) (i z)) enc encBool := by
  have htail : ComputableInPolyTime (fun z => (l z).tail) enc (encList encBool) := by
    simp only [← List.drop_one]
    exact listDropWithInput hl (.const 1)
  exact ite_decide (hi.decide_eq' (.const 0)) (.const false)
    ((ComputableInPolyTime.of_finite Bool.not (encIn := encBool) (encOut := encBool)).comp
      (listGetDWithInput htail (idxOfWithInput (hidden_poly ht) hi) true))

theorem encode_poly {v : α → Setting} (hm : ComputableInPolyTime m enc encKeys)
    (ht : ComputableInPolyTime t enc encKeys)
    (hv : ComputableInPolyTime (fun z : α × ℕ => v z.1 z.2) (encProd enc encNat) encBool)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun z => encode (m z) (t z) (v z) (i z)) enc encBool :=
  (ComputableInPolyTime.of_finite Bool.not (encIn := encBool) (encOut := encBool)).comp
    (hv.comp (id'.prod (listGetDWithInput ht (idxOfWithInput hm hi) 0)))

theorem direction_poly (hi : ComputableInPolyTime i enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun z => direction (i z) (x z)) enc Store.encMode := by
  have hl := left_poly hi
  have he (i x : ℕ) : direction i x =
      (decide (left i < x) && decide (x < left i+24), !(decide (left i < x))) := by
    simp [direction,← _root_.decide_not]
  simp_rw [he]
  exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => (p.1 && p.2,!p.1))
    (encIn := Store.encMode) (encOut := Store.encMode)).comp
      ((hl.binary_lt' hx).prod (hx.binary_lt' (hl.binary_add' (.const 24))))

theorem mode_poly (hm : ComputableInPolyTime m enc encKeys)
    (hq : ComputableInPolyTime Q enc encEvents) (hi : ComputableInPolyTime i enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun z => mode (m z) (Q z) (i z) (x z)) enc Store.encMode :=
  direction_poly
    (listGetDWithInput hq (idxOfWithInput hm hi) ([],[],0,false,[])).snd'.snd'.fst' hx

def RowsPoly (enc : α ↪ List Bool) (r : α → Rows) :=
  ComputableInPolyTime (fun z : α × ℕ => r z.1 z.2) (encProd enc encNat) Block.encIds

theorem labels_poly (ha : Block.Poly enc A) (hq : ComputableInPolyTime Q enc encEvents) :
    ComputableInPolyTime (fun z => labels (A z) (Q z)) enc encKeys :=
  marks_poly address_poly (Block.table_poly ha) hq

theorem bank_poly (ha : Block.Poly enc A) (hq : ComputableInPolyTime Q enc encEvents)
    (ht : ComputableInPolyTime t enc encKeys) :
    RowsPoly enc (fun z => bank (A z) (Q z) (t z)) := by
  have hm := (labels_poly ha hq).comp (.fst enc encNat)
  have hv := ht.comp (.fst enc encNat)
  have hr := Block.ids_poly ha
  exact (key_poly hm hv hr.fst').prod ((key_poly hm hv hr.snd'.fst').prod
    (key_poly hm hv hr.snd'.snd'))

theorem slots_poly (hn : ComputableInPolyTime N enc encUnary) (hr : RowsPoly enc r) :
    ComputableInPolyTime (fun z => slots (N z) (r z)) enc encEdgeList := by
  have hl := left_poly (.snd enc encNat)
  unfold slots
  apply flatMapWithInput (Tape.enumerate hn)
  unfold RowsPoly at hr
  unfold entries
  fun_prop

theorem occ_poly (hn : ComputableInPolyTime N enc encUnary) (hr : RowsPoly enc r)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun z => occ (N z) (r z) (i z)) enc encKeys := by
  unfold occ indices
  refine (ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp
    (filterWithInput (slots_poly hn hr) ?_)
  fun_prop

theorem fixed_poly (hn : ComputableInPolyTime N enc encUnary) (hr : RowsPoly enc r) :
    ComputableInPolyTime (fun z => fixed (N z) (r z)) enc encEdgeList := by
  have hw := width_poly hn
  have hl := left_poly (.snd enc encNat)
  unfold fixed
  refine ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ?_ ?_) ?_
  · unfold spacers
    fun_prop
  · unfold padding
    apply flatMapWithInput (Tape.enumerate hn)
    unfold pad
    fun_prop
  · apply flatMapWithInput (occ_poly hn hr (.const 0))
    simp only [signal,Bool.false_eq_true,ite_false]
    fun_prop

end SmithOdd.Pairing.Schedule.Grid
