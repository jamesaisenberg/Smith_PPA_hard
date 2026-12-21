module

public import ShortSchedule
public import SmithOdd.SelectorInterval

@[expose] public section

/-! The exact length of the pivot program. We expand the two real routes, both
inverse routes and both center steps, including four framing commands per visit.
No placement hypothesis is needed just to count the commands. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Steps SelectorBlock.Interval
open Pairing.Net (Gate names length_window)
open Pairing.Record (field)

/-- Physical movement within one block. -/
def localWord : Action → Wiring
  | .route b d => if d then route Fast.routes b.2 else retreat Fast.routes b.2
  | .center _ _ d => [link Fast.routes d]

/-- For a block with left boundary p and right boundary p+26. -/
def emit (p : ℕ) (a : Action) : Script :=
  visit p (p+26) (_root_.SmithOdd.Tape.rename (shift p) (localWord a))

def cost (a : Action) := (localWord a).length + 4
def length (P : List Action) := (P.map cost).sum

theorem emit_length (p : ℕ) (a : Action) : (emit p a).length = cost a := by
  simp [emit,cost,_root_.SmithOdd.Tape.rename]

theorem compile_length (W : Wiring) (P : List (ℕ × Action)) :
    (compile W (P.flatMap fun q => emit q.1 q.2)).length = length (P.map Prod.snd) := by
  simp [length,List.length_flatMap,emit_length,List.map_map,Function.comp_def]

theorem route_cost (b : Sel) (d e : Bool) :
    cost (.route (b,d) e) = if d then 19 else 15 := by
  cases d <;> cases e <;> simp only [cost,localWord,retreat] <;> rfl

theorem center_cost (b : Sel) (i : ℕ) (d : Bool) : cost (.center b i d) = 5 := rfl

theorem cost_inv (a : Action) : cost (inv a) = cost a := by
  cases a with
  | center => rfl
  | route b e => rcases b with ⟨b,d⟩; simp only [inv,route_cost]

theorem length_rev (P : List Action) : length (reverse P) = length P := by
  simp [length,reverse,List.map_map,Function.comp_def,cost_inv]

theorem length_app (P Q : List Action) : length (P++Q) = length P + length Q := by
  simp [length]

theorem length_cons (a : Action) (P : List Action) : length (a::P) = cost a + length P := by
  simp [length]

theorem length_writes (Q : List Gate) : length (writesV Q) = 39 * Q.length := by
  induction Q with
  | nil => rfl
  | cons g Q ih =>
    change length (enter (wr g,false) :: leave (zr g.1,true) :: Action.center (wr g) g.1 false ::
      writesV Q) = _
    rw [length_cons,length_cons,length_cons,ih]
    simp only [enter,leave,route_cost,center_cost,Bool.false_eq_true,↓reduceIte,List.length_cons]
    omega

theorem length_mains (Q : List Gate) (e : Bool) :
    length ((mains Q).map (fun a => Action.route a e)) = 19 * Q.length := by
  induction Q with
  | nil => rfl
  | cons g Q ih =>
    change length (Action.route (wr g,true) e :: (mains Q).map _) = _
    rw [length_cons,route_cost,ih]
    simp only [↓reduceIte,List.length_cons]
    omega

variable (M : Networks) (z : Known)

theorem length_middle : length (middle M z) = 19 * (5 + 5 * width z.val) := by
  have hu : length ((removeChecks M z).map leave) = 19 * (F0 M z).length + 57 := by
    unfold leave; rw [removeChecks,List.map_append,length_app,length_mains (F0 M z) false]; rfl
  have hv : length ((addChecks M z).map enter) = 19 + 19 * (G0 M z).length := by
    unfold enter; rw [addChecks,List.map_cons,length_cons,length_mains (G0 M z) true]; rfl
  rw [middle,length_app,hv,hu]
  simp only [F0,G0,field,List.length_append,List.length_map,List.length_range,List.length_cons,
    List.length_nil]
  omega

theorem equations : (F M z).length + (G M z).length + 3 = Tape.size M z := by
  have hl := congrArg List.length (totalL M z)
  have hr := congrArg List.length (totalR M z)
  simp only [List.length_cons,names,List.length_map,length_window] at hl hr
  unfold Tape.size
  omega

def blocks : List Sel :=
  [chooseY M z,beginX M z,check M z,finishC M z,veto M z] ++
  (F M z ++ G M z).map wr ++ (names (F M z ++ G M z)).map zr

theorem length_blocks : (blocks M z).length = 2 * Tape.size M z - 1 := by
  rw [←equations]
  simp only [blocks,names,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem length_script : length (script M z) = 39 * Tape.size M z + 95 * width z.val + 47 := by
  have hf : length (front M z) = 64 := rfl
  rw [script,length_app,length_app,length_app,hf,length_writes,length_middle,length_rev,
    length_cons,length_writes,fire,center_cost,←equations]
  omega

/-- The public center follows 59 commands and two framing commands. -/
theorem public_offset :
    ∃ U V, script M z = U ++ fire (cv M z) :: V ∧ length U + 2 = 61 := by
  exact ⟨(front M z).take 5, writesV (F M z) ++ middle M z ++
    reverse (fire (cc M z) :: writesV (G M z)),by simp [script,front],rfl⟩

end SmithOdd.Short.Visits
