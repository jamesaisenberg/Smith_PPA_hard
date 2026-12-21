module
public import EightActive

/-! The enlarged window closes the read in reverse order. Both old and new
holes disconnect the active window. Iteration needs no isolation invariant. -/
@[expose] public section
namespace SmithOdd.Hub.Window
open Network Pairing
variable (E : Window) {r : ℕ}

def eightColor (t : Color ℕ) (i : ℕ) :=
  if i = 0 then false else if i < E.width then true else t (8+(i-E.width))

theorem eightColor_read (hw : 0 < E.width) (t : Color ℕ) (i : ℕ) :
    E.eightColor t (E.width+i) = t (8+i) := by
  simp [eightColor,hw.ne']

theorem eightExtend_new (h : E.Ready r) {k : ℕ} (hk : k < 8) (ho : k%2 = 1) :
    (E.add true r).allows (E.eightColor (Eight.paint k)) := by
  let t := Eight.paint k
  have hw := h.positive
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := Eight.active hk ho
  have hin : E.eightColor t (E.input true) = true := by
    rw [show E.input true = E.width+5 by rfl,E.eightColor_read hw]; exact ha
  refine ⟨h.congr _ _ ?_ (h.flat true),?_,?_,?_⟩
  · intro i hi
    by_cases hi' : i = 0
    · subst i; exact hin.symm
    simp [close,eightColor,hi,hi']
  · rw [E.eightColor_read hw,E.eightColor_read hw]; exact hc
  · rw [E.eightColor_read hw,E.eightColor_read hw]; exact hd
  · rw [show E.output true = E.width+0 by rfl,E.eightColor_read hw]
    exact hb

variable (C : ChordRing)

theorem eightRetain (h : E.Ready C.r) (hc : E.Cuts C)
    {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+8) C.l (C.l+6) j c m) (hj : j < C.n) :
    ¬ (E.add true C.r).Joined (C.eightGrow) ((C.eightGrow).physical j c m) := by
  intro joined
  apply hc j c m (C.eightOld_pattern he hj).1
  intro f u hp hf hu
  obtain ⟨g,hg,hold,hpos,hnew⟩ := C.eightLift_old he hj u hu
  have hz := hold 0 C.many
  have hz' : f 0 = u 0 := by simpa only [h.pivot] using hp 0 C.many
  have hext (i : ℕ) (hi : i < C.r+6) : E.extend f (f 0) ((E.add true C.r).port i) = g i := by
    simp only [add]
    by_cases ho : i < C.r
    · simp [ho,extend,(h.pins i ho).1,hold i ho,hp i ho]
    obtain ⟨k,rfl⟩ : ∃ k, i = C.r+k := ⟨i-C.r,by omega⟩
    simp [extend,hnew k (by omega),hz']
  obtain ⟨ha,hb⟩ := joined _ _ hext (E.extend_old true h f hf) hg
  constructor
  · intro i hi
    have ht := ha i (by change i < E.width+6; omega)
    simpa only [extend,ite_eq_left hi,hz] using ht
  · intro i hi
    change ∀ i < C.r+6+(C.n+8), g i = g 0 at hb
    by_cases ho : i < C.r
    · rw [← hold i ho,hb i (by omega),hz]
    obtain ⟨k,rfl⟩ : ∃ k, i = C.r+k := ⟨i-C.r,by omega⟩
    rw [← hpos k (by omega),hb (C.pos k) (by unfold ChordRing.pos; omega),hz]

theorem eightCuts_add (h : E.Ready C.r) (hc : E.Cuts C) : (E.add true C.r).Cuts (C.eightGrow) := by
  intro j c m he
  change ChordParity.Exit (C.n+8) C.l (C.l+6) j c m at he
  by_cases hj : j < C.n
  · exact E.eightRetain C h hc he hj
  obtain ⟨k,hk,ho,rfl,rfl,hm,ht⟩ := C.eightNew_pattern he (by omega)
  obtain ⟨g,hg,hz,hpin,hread,i,hi,hne⟩ := C.eightLift_new hk ho hm ht
  intro joined
  have hext (i : ℕ) (hi : i < C.r+6) :
      E.eightColor (Eight.paint k) ((E.add true C.r).port i) = g i := by
    simp only [add]
    by_cases ho : i < C.r
    · rw [ite_eq_left ho]
      by_cases h0 : i = 0
      · subst i; rw [h.pivot,hz]; rfl
      have hn := mt (h.pins i ho).2 h0
      rw [eightColor,ite_eq_right hn,ite_eq_left (h.pins i ho).1,hpin _ (by omega) ho]
    · obtain ⟨l,rfl⟩ : ∃ l, i = C.r+l := ⟨i-C.r,by omega⟩
      rw [ite_eq_right ho,Nat.add_sub_cancel_left,E.eightColor_read h.positive,hread _ (by omega)]
  have ha := (joined _ _ hext (E.eightExtend_new h hk ho) hg).2 i hi
  rw [hz,hne] at ha; contradiction

end SmithOdd.Hub.Window


namespace SmithOdd.Hub
open Network Pairing

structure SmallChain where
  ring : ChordRing
  response : ResponseSpec ring
  exterior : Bool → Bool → Bool → Window
  ready : ∀ a t x, (exterior a t x).Ready ring.r
  cuts : ∀ a t x, (exterior a t x).Cuts ring

namespace SmallChain

def start : SmallChain where
  ring := ChordRing.base
  response := ChordRing.baseResponse
  exterior := Window.writer
  ready := Window.writer_ready
  cuts := Window.base_cuts

def push (A : SmallChain) : SmallChain where
  ring := A.ring.eightGrow
  response := A.ring.eightGrowResponse A.response
  exterior a t x := (A.exterior a t x).add true A.ring.r
  ready a t x := (A.exterior a t x).ready_add true A.ring.many (A.ready a t x)
  cuts a t x := (A.exterior a t x).eightCuts_add A.ring (A.ready a t x) (A.cuts a t x)

def build : ℕ → SmallChain
  | 0 => start
  | k+1 => (build k).push

open ReadChain in
theorem layout (k : ℕ) :
    (build k).ring.r = 14+6*k ∧ (build k).ring.n = 58+8*k ∧
    (build k).ring.l = 19 ∧
    (∀ a t x, ((build k).exterior a t x).width = 38+6*k) ∧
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

end SmallChain
end SmithOdd.Hub
