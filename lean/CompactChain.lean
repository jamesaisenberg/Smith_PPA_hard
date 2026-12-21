import Compact
import PathCost

/-! Attach any number of eight-position reads to the smaller base.
The exterior window uses two extra labels for the return continuation.
The program and the storage piece can therefore be compared directly. -/
namespace SmithOdd.Hub.CompactChain
open Network Pairing

def start : SmallChain where
  ring := Compact.base
  response := Compact.response
  exterior := Fast.writer
  ready := Fast.writer_ready
  cuts := Compact.cuts_writer

def build : ℕ → SmallChain
  | 0 => start
  | k+1 => (build k).push

open ReadChain in
theorem layout (k : ℕ) :
    (build k).ring.r = 14+6*k ∧ (build k).ring.n = 34+8*k ∧
    (build k).ring.l = 11 ∧
    (∀ a t x, ((build k).exterior a t x).width = 32+6*k) ∧
    (∀ b, (build k).response.target b = ChordCore.target (!b) ++ signals k (!b)) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ => by rw [signals]; exact (List.append_nil _).symm⟩
  | succ L ih =>
    obtain ⟨hr,hn,hl,hw,ht⟩ := ih
    change (build L).ring.r+6 = _ ∧ (build L).ring.n+8 = _ ∧ (build L).ring.l = _ ∧
      (∀ a t x, ((build L).exterior a t x).width+6 = _) ∧
      (∀ b, (build L).response.target b ++ signal (build L).ring.r (!b) = _)
    refine ⟨by omega,by omega,hl,fun a t x => by have := hw a t x; omega,?_⟩
    intro b
    rw [ht,hr,signals,signals,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc]

theorem all_cuts (k : ℕ) (a t x : Bool) :
    ((build k).exterior a t x).Cuts (build k).ring := (build k).cuts a t x

theorem covered {D : Scheme} {dirs : ℕ} (A : Site D (build dirs).ring)
    (he : ∀ b, ∃ a t x, A.Presents b ((build dirs).exterior a t x)) :
    A.Covered := by
  intro b
  obtain ⟨a,t,x,h⟩ := he b
  exact ⟨_,A.exposes h,(build dirs).cuts a t x⟩

end SmithOdd.Hub.CompactChain
#print axioms SmithOdd.Hub.CompactChain.layout
#print axioms SmithOdd.Hub.CompactChain.all_cuts
#print axioms SmithOdd.Hub.CompactChain.covered

namespace SmithOdd.Hub.CompactChain
open Network Pairing Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- The first eleven legs attach to ring positions. Terminals 12 and 13
are simply joined to each other. -/
def terminalSites : List ℕ := [28,26,22,30,8,21,4,2,14,32,19]
def internal : Pairing.Wiring :=
  [(1,10),(3,15),(5,20),(6,31),(7,12),(9,13),(16,29),(18,25),(23,27),(24,33)]

def displayed :=
  (terminalSites.zipIdx 1).map (fun e => (e.2,14+e.1)) ++ rename (14+·) internal ++ [(12,13)]
def canonical (e : ℕ × ℕ) := (min e.1 e.2,max e.1 e.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem table_exact : (displayed.map canonical).Perm (Compact.base.body.map canonical) := by
  decide +kernel

variable (pin pos : ℕ → ℕ)
def baseName (i : ℕ) := if i < 14 then pin i else pos (i-14)
def cellName (j i : ℕ) :=
  if i < 8 then pos (34+8*j+i) else if i < 14 then pin (14+6*j+(i-8)) else pos 0
def emit (k : ℕ) :=
  rename (baseName pin pos) Compact.base.legs ++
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
    have hl : C.n = 34+8*L := (layout L).2.1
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
      (lookup hs hx (((ComputableInPolyTime.const 34).binary_add'
        ((ComputableInPolyTime.const 8).binary_mul' hj)).binary_add' hi))
      (ite_decide (hi.binary_lt' (.const 14))
        (lookup hp hx (((ComputableInPolyTime.const 14).binary_add'
          ((ComputableInPolyTime.const 6).binary_mul' hj)).binary_add' (hi.binary_sub' (.const 8))))
        (lookup hs hx (.const 0)))
  exact (rename_poly hb (.const Compact.base.legs)).listAppend'
    (flatMapWithInput (enumerate hk) (rename_poly hc (.const Eight.wires)))

end SmithOdd.Hub.CompactChain

#print axioms SmithOdd.Hub.CompactChain.table_exact
#print axioms SmithOdd.Hub.CompactChain.emit_eq
#print axioms SmithOdd.Hub.CompactChain.emit_poly
