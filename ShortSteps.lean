module

public import Routes
public import ShortPublic
public import SmithOdd.SelectorSchedule

@[expose] public section

/-! The selector is the only active block. A gate has a single main and a
single zero check. Guard lists describe the blocks already in place at a
center; they are specifications and are never re-emitted as visits. -/
namespace SmithOdd.Short.Steps
open Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Pairing.Net
open Pairing.Record (holds_append)
open Pairing.Script (hot cold)

abbrev Sel := Lit × Lit × Lit × Lit
abbrev Armed := Sel × Bool
abbrev Guard := List Armed

def inputs (b : Sel) := [b.2.1,b.2.2.1,b.1,b.2.2.2]
def eval (v : Setting) (b : Sel) (side : Bool) :=
  if side then SelectorBlock.new (Block.read v b.1) (Block.read v b.2.1) (Block.read v b.2.2.1) (Block.read v b.2.2.2)
  else SelectorBlock.old (Block.read v b.1) (Block.read v b.2.2.2)

def seen (v : Setting) (b : Sel) (w : Wiring) :=
  Fast.judge (Block.read v b.1) (Block.read v b.2.1) (Block.read v b.2.2.1) (Block.read v b.2.2.2) w

def ready (v : Setting) (H : Guard) := ∀ e ∈ H, eval v e.1 e.2 = true

theorem end_test (b : Sel) (v : Setting) (side : Bool) :
    seen v b (if side then Fast.right else Fast.left) ↔
      eval v b side = true := by
  cases side
  · exact (Fast.outcomes ..).1
  · exact (Fast.outcomes ..).2.1

theorem prefix_test {b : Sel} {v : Setting} {side : Bool} (h : eval v b side = true) :
    ∀ w ∈ history Fast.start (if side then Fast.after else Fast.before),
      seen v b w := by
  intro w hw
  apply oneCircuit_sound
  cases side
  · exact List.all_eq_true.mp ((Fast.prefixes ..).1 h) w hw
  · exact List.all_eq_true.mp ((Fast.prefixes ..).2 h) w hw

/-- Every intermediate matching during installation of V is safe if H,U stay
fixed and H,U imply H,V. For the removal of U, interchange the two lists. -/
theorem protected_install {H U V : Guard} {v : Setting}
    (h : ready v H ∧ ready v U → ready v V) {partialV : Guard}
    (hpart : partialV ⊆ V) {b : Sel} {side : Bool} (hb : (b,side) ∈ V)
    {w : Wiring} (hw : w ∈ history Fast.start
      (if side then Fast.after else Fast.before)) :
    (ready v H ∧ ready v U ∧ ready v partialV ∧ seen v b w) ↔ ready v H ∧ ready v U := by
  constructor
  · exact fun hp => ⟨hp.1,hp.2.1⟩
  · intro hp
    have hV := h hp
    exact ⟨hp.1,hp.2,fun _ he => hV _ (hpart he),prefix_test (hV (b,side) hb) w hw⟩

structure Center where
  target : ℕ
  guard : Guard
  main : Sel
  rev : Bool

def old (v : Setting) (c : Center) :=
  ready v c.guard ∧ eval v c.main c.rev = true
def new (v : Setting) (c : Center) :=
  ready v c.guard ∧ eval v c.main (!c.rev) = true
def passes (v : Setting) (c : Center) :=
  ready v c.guard ∧ seen v c.main Fast.thirdRow

theorem xor_rule (v : Setting) (c : Center) :
    passes v c ↔ ¬(old v c ↔ new v c) := by
  simp only [passes,old,new,seen,(Fast.outcomes ..).2.2,eval,SelectorBlock.new]
  cases c.rev <;> cases SelectorBlock.old (Block.read v c.main.1) (Block.read v c.main.2.2.2)
    <;> cases (Block.read v c.main.2.1 && !Block.read v c.main.2.2.1) <;> simp

def Walk (v : Setting) : List Center → Prop → Prop → Prop
  | [], p, q => p ↔ q
  | c :: L,p,q => (p ↔ old v c) ∧ Walk v L (new v c) q

variable {v : Setting} {L R : List Center} {p q t : Prop}
theorem Walk.left (h : Walk v L p q) (e : t ↔ p) : Walk v L t q := by
  cases L with
  | nil => exact e.trans h
  | cons c L => exact ⟨e.trans h.1,h.2⟩

theorem Walk.append (h : Walk v L p q) (k : Walk v R q t) : Walk v (L++R) p t := by
  induction L generalizing p with
  | nil => exact k.left h
  | cons c L ih => exact ⟨h.1,ih h.2⟩

theorem Walk.right (h : Walk v L p q) (e : q ↔ t) : Walk v L p t := by
  simpa using h.append (R := []) (t := t) e

def flip (c : Center) : Center := { c with rev := !c.rev }
def undo (L : List Center) := L.reverse.map flip

theorem Walk.undo (h : Walk v L p q) : Walk v (Steps.undo L) q p := by
  induction L generalizing p with
  | nil => exact Iff.symm h
  | cons c L ih =>
    simp only [Steps.undo,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact (ih h.2).append (R := [flip c]) ⟨Iff.rfl,(show new v (flip c) ↔ old v c by
      simp [new,flip,old]).trans h.1.symm⟩

def wr (g : Gate) : Sel := (hot,g.2.1,neg g.2.2,(g.1,false))
def zr (i : ℕ) : Sel := (hot,hot,hot,(i,false))
def zeros (L : List Gate) : Guard := (names L).map (fun i => (zr i,true))
def mains (L : List Gate) : Guard := L.map (fun g => (wr g,true))
def writeCenter (H : Guard) (g : Gate) (Q : List Gate) : Center :=
  ⟨g.1,H ++ zeros Q,wr g,false⟩
def writes (H : Guard) : List Gate → List Center
  | [] => []
  | g :: Q => writeCenter H g Q :: writes (H ++ [(wr g,true)]) Q

theorem ready_append (H J : Guard) : ready v (H ++ J) ↔ ready v H ∧ ready v J := by
  simp only [ready,List.forall_mem_append]

theorem ready_cons (a : Armed) (H : Guard) :
    ready v (a::H) ↔ eval v a.1 a.2 = true ∧ ready v H := by
  simp only [ready,List.forall_mem_cons]

theorem wr_test (hv : v 0 = false) (g : Gate) :
    eval v (wr g) true = true ↔ v g.1 = (Block.read v g.2.1 && Block.read v g.2.2) := by
  simp [eval,wr,hot,Block.read,neg,hv,SelectorBlock.new,SelectorBlock.old]

theorem wr_old (hv : v 0 = false) (g : Gate) :
    eval v (wr g) false = true ↔ v g.1 = false := by
  simp [eval,wr,hot,Block.read,hv,SelectorBlock.old]

theorem ready_mains (hv : v 0 = false) (Q : List Gate) :
    ready v (mains Q) ↔ Holds v Q := by
  simp only [mains,ready,Holds,List.forall_mem_map,wr_test hv]

theorem ready_zeros (hv : v 0 = false) (Q : List Gate) :
    ready v (zeros Q) ↔ ∀ i ∈ names Q, v i = false := by
  simp [zeros,zr,ready,eval,SelectorBlock.new,SelectorBlock.old,Block.read,hot,hv]

theorem writes_walk (hv : v 0 = false) (H : Guard) (Q : List Gate) :
    Walk v (writes H Q) (ready v H ∧ ready v (zeros Q)) (ready v H ∧ Holds v Q) := by
  induction Q generalizing H with
  | nil => simp [writes,Walk,zeros,names,ready,Holds]
  | cons g R ih =>
    rw [writes,Walk]
    constructor
    · rw [old,writeCenter,ready_append,ready_zeros hv,ready_zeros hv]
      simp only [wr_old hv,names,List.map_cons,List.forall_mem_cons]
      tauto
    refine ((ih (H ++ [(wr g,true)])).left (t := new v (writeCenter H g R)) ?_).right ?_
    · simp only [new,writeCenter,ready_append,Bool.not_false,ready_cons,wr_test hv]
      have hn : ready v [] := by intro e he; cases he
      tauto
    · simp only [ready_append,ready_cons,wr_test hv,Holds,List.forall_mem_cons]
      have hn : ready v [] := by intro e he; cases he
      tauto


variable (M : Networks) (z : Known)
def beginX : Sel := (cold,(A M z,false),(y M z,false),(x M z,false))
def chooseY : Sel := ((A M z,false),(T M z,false),(x M z,false),(y M z,false))
def veto : Sel := (hot,D M z,(x M z,true),cold)
def finishC : Sel := (cold,RV M z,cold,(1,false))
def check : Sel := (hot,hot,cold,LV M z)
def source : Guard := (check M z,true) :: mains (LG M z) ++ zeros (F M z)
def away : Guard := [(veto M z,true),(chooseY M z,true),(check M z,true)] ++ mains (LG M z)
def back : Guard := (finishC M z,true) :: mains (RG M z)
def cx : Center := ⟨x M z,source M z,beginX M z,false⟩
def cy : Center := ⟨y M z,source M z,chooseY M z,false⟩
def cv : Center := ⟨0,(chooseY M z,true) :: source M z,veto M z,false⟩
def cc : Center := ⟨1,mains (RG M z) ++ zeros (G M z),finishC M z,false⟩

/-- Precisely one list entry per center. Guard specifications record the active
blocks, including the old zero checks still needed after the current step. -/
def run :=
  cx M z :: cy M z :: cv M z ::
    (writes (away M z) (F M z) ++ undo (cc M z :: writes (back M z) (G M z)))

theorem testX (hv : v 0 = false) :
    ¬old v (cx M z) ∧ (new v (cx M z) ↔ old v (cy M z)) := by
  simp [old,new,cx,cy,beginX,chooseY,eval,cold,Block.read,SelectorBlock.new,SelectorBlock.old,hv]

theorem testY (hv : v 0 = false) :
    new v (cy M z) ↔ old v (cv M z) := by
  simp only [old,new,cv,cy,ready_cons,eval,SelectorBlock.old]
  simp [veto,Block.read,cold,hot,hv,and_comm]

theorem check_test (hv : v 0 = false) :
    eval v (check M z) true = true ↔ Block.read v (LV M z) = true := by
  simp [eval,check,SelectorBlock.new,SelectorBlock.old,hot,cold,Block.read,hv]

theorem choose_test :
    eval v (chooseY M z) true = active M z v := by
  simp [eval,chooseY,active,Block.read]

theorem veto_test (hv : v 0 = false) :
    eval v (veto M z) true = survives M z v := by
  simp [eval,veto,survives,hot,cold,Block.read,hv,SelectorBlock.new,SelectorBlock.old]

theorem finish_test (hv : v 0 = false) :
    eval v (finishC M z) true = Block.read v (RV M z) := by
  simp [eval,finishC,cold,Block.read,hv,SelectorBlock.new,SelectorBlock.old]

theorem away_iff (hv : v 0 = false) :
    ready v (away M z) ↔
    Holds v (LG M z) ∧ Block.read v (LV M z) = true ∧ active M z v = true ∧
      survives M z v = true := by
  simp only [away,List.cons_append,List.nil_append,ready_cons,ready_mains hv,check_test M z hv,
    choose_test M z,veto_test M z hv]
  tauto

theorem src_iff (hv : v 0 = false) :
    ready v (source M z) ↔
    Holds v (LG M z) ∧ Block.read v (LV M z) = true ∧ blank M z v := by
  simp only [source,List.cons_append,ready_cons,ready_append,ready_mains hv,check_test M z hv,
    ready_zeros hv,blank]
  tauto

theorem public_exact (hv : v 0 = false) :
    passes v (cv M z) ↔ hit M z v := by
  rw [xor_rule,cv,old,new]
  simp only [ready_cons,src_iff M z hv,choose_test M z,Bool.not_false,veto_test M z hv,hit]
  have ho : eval v (veto M z) false = true := by
    simp [eval,veto,SelectorBlock.old,hot,cold,Block.read,hv]
  rw [ho,Bool.eq_false_iff]
  tauto

theorem public_new (hv : v 0 = false) :
    new v (cv M z) ↔ ready v (away M z) ∧ ready v (zeros (F M z)) := by
  simp only [cv,new,ready_cons,src_iff M z hv,choose_test M z,Bool.not_false,
    veto_test M z hv,away_iff M z hv,ready_zeros hv,blank]
  tauto

theorem shared (hv : v 0 = false) :
    (ready v (away M z) ∧ Holds v (F M z)) ↔ (ready v (back M z) ∧ Holds v (G M z)) := by
  rw [away_iff M z hv,back,ready_cons,finish_test M z hv,ready_mains hv]
  have h := Tape.exchange M z hv
  tauto

theorem last_walk (hv : v 0 = false) :
    Walk v (cc M z :: writes (back M z) (G M z)) False
      (ready v (back M z) ∧ Holds v (G M z)) := by
  rw [Walk]
  constructor
  · simp [cc,old,finishC,eval,SelectorBlock.old,cold,Block.read,hv]
  · refine (writes_walk hv _ _).left ?_
    simp only [cc,new,ready_append,back,ready_cons,Bool.not_false]
    tauto

/-- On every tape the endpoints reject and consecutive centers agree across
the noncentral visits. The only public center changes precisely on hits. -/
theorem verified (hv : v 0 = false) :
    Walk v (run M z) False False ∧
      (passes v (cv M z) ↔ ∃ s, change z.val s true false ∧
        bits v 0 (Tape.size M z) = publicTape M z s) := by
  refine ⟨?_,(public_exact M z hv).trans (hit_iff hv)⟩
  have hx := testX M z hv
  exact ⟨(iff_false_intro hx.1).symm,hx.2,testY M z hv,
    (((writes_walk hv (away M z) (F M z)).left (public_new M z hv)).right
      (shared M z hv)).append (last_walk M z hv).undo⟩

end SmithOdd.Short.Steps
