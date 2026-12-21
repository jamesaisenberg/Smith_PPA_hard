import PathPhysical
import EightChain
import SmithOdd.ReadTime
import SmithOdd.HubEmit

/-! Cost of generating the two new components given the input labels. -/
namespace SmithOdd.OddPath
open Network Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Hub

/-- In the upstream weave convention, socket names start at 2. -/
def emitPath (p : ℕ) (a : ℕ → ℕ) (M : ℕ → Wires ℕ) (m : ℕ) (b : ℕ → ℕ) :=
  (0,T m) :: (T m,b p) :: weave p a M (fun i => i-1) m b

theorem emit_poly {α : Type} {enc : α ↪ List Bool}
    {p m : α → ℕ} {a b : α → ℕ → ℕ} {M : α → ℕ → Wires ℕ}
    (hp : ComputableInPolyTime p enc encNat) (ha : Names enc a)
    (hM : ComputableInPolyTime (fun x => M x 0) enc encEdgeList)
    (hm : ComputableInPolyTime m enc encUnary) (hb : Names enc b) :
    ComputableInPolyTime (fun z => emitPath (p z) (a z) (M z) (m z) (b z))
      enc encEdgeList := by
  have hloc : Names enc (fun _ i => i-1) :=
    (ComputableInPolyTime.snd enc encNat).binary_sub' (.const 1)
  have hw := weave_poly (M := M) hp ha hM hloc hm hb
  have ht : ComputableInPolyTime (fun z => T (m z)) enc encNat :=
    index_at (unary_to_binary.comp hm) 2
  have h0 := (ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 0).prod ht
  have h1 := ht.prod (lookup hb .id' hp)
  unfold emitPath
  fun_prop
end SmithOdd.OddPath

namespace SmithOdd.Hub.SmallChain
open Network Pairing Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Positions wired to terminals 1,...,13, followed by internal pairs. -/
def terminalSites : List ℕ := [54,20,38,28,56,50,27,44,22,2,14,8,31]
def internal : Pairing.Wiring :=
  [(1,6),(3,10),(4,53),(5,29),(7,12),(9,16),(11,32),
   (13,18),(15,33),(17,30),(21,35),(23,41),(24,37),(26,47),
   (34,39),(36,43),(40,45),(42,49),(46,51),(48,55),(52,57)]

def displayed :=
  (terminalSites.zipIdx 1).map (fun e => (e.2,14+e.1)) ++ rename (14+·) internal
def canonical (e : ℕ × ℕ) := (min e.1 e.2,max e.1 e.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem table_exact : (displayed.map canonical).Perm (ChordRing.base.body.map canonical) := by
  decide +kernel

variable (pin pos : ℕ → ℕ)
def baseName (i : ℕ) := if i < 14 then pin i else pos (i-14)
def cellName (j i : ℕ) :=
  if i < 8 then pos (58+8*j+i) else if i < 14 then pin (14+6*j+(i-8)) else pos 0
def emit (k : ℕ) :=
  rename (baseName pin pos) ChordRing.base.legs ++
    (List.range k).flatMap (fun j => rename (cellName pin pos j) Eight.wires)

private theorem grow_legs (C : ChordRing) (f : ℕ → ℕ) :
    rename f C.eightGrow.legs = rename (f ∘ C.eightEmbed) C.legs ++
      rename (f ∘ C.eightCell) Eight.wires := by
  simp only [ChordRing.legs,ChordRing.chord,ChordRing.eightGrow,ChordRing.eightAppendBody,rename,
    List.map_cons,List.map_append,List.map_map,Function.comp_def,ChordRing.eightEmbed_pos]
  rfl

theorem emit_eq (k : ℕ) (f : ℕ → ℕ)
    (ha : ∀ i < (build k).ring.r, f i = pin i)
    (hb : ∀ i, f ((build k).ring.r+i) = pos i) :
    rename f (build k).ring.legs = emit pin pos k := by
  induction k generalizing f with
  | zero =>
    have he : f = baseName pin pos := by
      funext i
      unfold baseName
      split
      next hi => exact ha _ hi
      next hi =>
        have h : (build 0).ring.r = 14 := rfl
        have ht := hb (i-14)
        rw [h,Nat.add_sub_of_le (by omega)] at ht
        exact ht
    rw [he,emit,List.range_zero,List.flatMap_nil,List.append_nil]; rfl
  | succ L ih =>
    let C := (build L).ring
    have hr : C.r = 14+6*L := (layout L).1
    have hl : C.n = 58+8*L := (layout L).2.1
    change ∀ i < C.r+6, f i = pin i at ha
    change ∀ i, f (C.pos i) = pos i at hb
    have he : f ∘ C.eightCell = cellName pin pos L := by
      funext i
      unfold Function.comp ChordRing.eightCell cellName
      split
      · rw [hb,hl]
      split
      · rw [ha _ (by omega),hr]
      · exact hb 0
    change rename f C.eightGrow.legs = _
    rw [emit,List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc,
      grow_legs,he]
    refine congrArg (· ++ _) (ih _ ?_ ?_)
    · intro i hi
      change i < C.r at hi
      rw [Function.comp_apply,C.eightEmbed_pin hi,ha _ (by omega)]
    · intro i
      rw [Function.comp_apply,ChordRing.eightEmbed_pos]
      exact hb _

theorem emit_poly {α : Type} {enc : α ↪ List Bool}
    {pin pos : α → ℕ → ℕ} {k : α → ℕ}
    (hp : Names enc pin) (hs : Names enc pos) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => emit (pin x) (pos x) (k x)) enc encEdgeList := by
  have hb : Names enc (fun x => baseName (pin x) (pos x)) := by
    have hx := ComputableInPolyTime.fst enc encNat
    have hi := ComputableInPolyTime.snd enc encNat
    exact ite_decide (hi.binary_lt' (.const 14)) hp
      (lookup hs hx (hi.binary_sub' (.const 14)))
  have hc : Names (encProd enc encNat) (fun z : α × ℕ => cellName (pin z.1) (pos z.1) z.2) := by
    have hx := (ComputableInPolyTime.fst (encProd enc encNat) encNat).fst'
    have hj := (ComputableInPolyTime.fst (encProd enc encNat) encNat).snd'
    have hi := ComputableInPolyTime.snd (encProd enc encNat) encNat
    exact ite_decide (hi.binary_lt' (.const 8))
      (lookup hs hx (((ComputableInPolyTime.const 58).binary_add'
        ((ComputableInPolyTime.const 8).binary_mul' hj)).binary_add' hi))
      (ite_decide (hi.binary_lt' (.const 14))
        (lookup hp hx (((ComputableInPolyTime.const 14).binary_add'
          ((ComputableInPolyTime.const 6).binary_mul' hj)).binary_add' (hi.binary_sub' (.const 8))))
        (lookup hs hx (.const 0)))
  exact (rename_poly hb (.const ChordRing.base.legs)).listAppend'
    (flatMapWithInput (enumerate hk) (rename_poly hc (.const Eight.wires)))

end SmithOdd.Hub.SmallChain

#print axioms SmithOdd.OddPath.emit_poly
#print axioms SmithOdd.Hub.SmallChain.table_exact
#print axioms SmithOdd.Hub.SmallChain.emit_eq
#print axioms SmithOdd.Hub.SmallChain.emit_poly
