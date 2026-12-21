module

public import ShortAdapter

@[expose] public section

/-! The program actually emitted has only constant-size visits. Its semantics keeps
the active multiset of blocks and recovers the full guard at each center. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Steps
open Pairing.Net (Gate names)

/-- One visit to an individual block. The full guard is deliberately absent. -/
inductive Action
  | route (b : Armed) (entering : Bool)
  | center (b : Sel) (target : ℕ) (rev : Bool)

abbrev Bank := Multiset Armed
def enter (b : Armed) := Action.route b true
def leave (b : Armed) := Action.route b false
def fire (c : Center) := Action.center c.main c.target c.rev
def inv : Action → Action
  | .route b d => .route b (!d)
  | .center b i d => .center b i (!d)
def reverse (P : List Action) := P.reverse.map inv

def ok (v : Setting) (H : Bank) := ∀ e ∈ H, Steps.eval v e.1 e.2 = true

/-- Exact noncentral obligation, including the start, each intermediate splice,
and the endpoint. Traversing the same history backwards preserves this property. -/
def Safe (v : Setting) (H : Bank) (b : Armed) :=
  ∀ w ∈ history Fast.start (if b.2 then Fast.after else Fast.before),
    (ok v H ∧ seen v b.1 w) ↔ ok v H

variable {v : Setting} {H J K : Bank} {a : Armed}
variable {P Q : List Action} {L R : List Center}

theorem safe (h : ok v H → Steps.eval v a.1 a.2 = true) : Safe v H a :=
  fun w hw => ⟨And.left,fun hH => ⟨hH,prefix_test (h hH) w hw⟩⟩

theorem ok_add (H J : Bank) : ok v (H + J) ↔ ok v H ∧ ok v J := by
  simp only [ok,Multiset.mem_add,or_imp,forall_and]

theorem ok_one (a : Armed) : ok v {a} ↔ Steps.eval v a.1 a.2 = true := by
  simp [ok]

theorem ok_list (U : Guard) : ok v (↑U) ↔ ready v U := by
  simp only [ok,Multiset.mem_coe,ready]

theorem cons (a : Armed) (U : Guard) : (↑(a::U) : Bank) = {a} + ↑U := by
  rw [Multiset.singleton_add]
  rfl

def start (c : Center) : Bank := ↑c.guard + {(c.main,c.rev)}
def stop (c : Center) : Bank := ↑c.guard + {(c.main,!c.rev)}

/-- The last index is the reconstructed center trace with all guards attached.
The route constructors require safety even for tapes rejected at both ends. -/
inductive Runs (v : Setting) : Bank → List Action → Bank → List Center → Prop
  | nil (H : Bank) : Runs v H [] H []
  | append {H J K : Bank} {P Q : List Action} {L R : List Center} : Runs v H P J L → Runs v J Q K R → Runs v H (P++Q) K (L++R)
  | install {H : Bank} {a : Armed} : Safe v H a → Runs v H [enter a] (H+{a}) []
  | remove {H : Bank} {a : Armed} : Safe v H a → Runs v (H+{a}) [leave a] H []
  | center (c : Center) : Runs v (start c) [fire c] (stop c) [c]

theorem Runs.backwards (h : Runs v H P J L) :
    Runs v J (reverse P) H (Steps.undo L) := by
  induction h with
  | nil => exact .nil _
  | append _ _ ih₁ ih₂ =>
    simp only [reverse,Steps.undo,List.reverse_append,List.map_append]
    exact ih₂.append ih₁
  | install h => exact .remove h
  | remove h => exact .install h
  | center c =>
    have he : stop (Steps.flip c) = start c := by simp [stop,start,Steps.flip]
    rw [←he]
    exact .center (Steps.flip c)

theorem install_all (H : Bank) (V : Guard) (h : ok v H → ready v V) :
    Runs v H (V.map enter) (H + ↑V) [] := by
  induction V generalizing H with
  | nil => simpa using (Runs.nil (v := v) H)
  | cons a V ih =>
    have h₁ := Runs.install (a := a) (safe (fun ho => ((ready_cons _ _).mp (h ho)).1))
    have h₂ := ih (H + {a}) (fun ho => ((ready_cons _ _).mp (h ((ok_add _ _).mp ho).1)).2)
    rw [cons,←Multiset.add_assoc]
    exact h₁.append h₂

theorem remove_all (H : Bank) (V : Guard) (h : ok v H → ready v V) :
    Runs v (H + ↑V) (V.map leave) H [] := by
  induction V with
  | nil => simpa using (Runs.nil (v := v) H)
  | cons a V ih =>
    have h₁ := Runs.remove (a := a) (H := H + ↑V)
      (safe (fun ho => ((ready_cons _ _).mp (h ((ok_add _ _).mp ho).1)).1))
    have h₂ := ih (fun ho => ((ready_cons _ _).mp (h ho)).2)
    rw [cons,Multiset.add_comm ({a} : Bank),←Multiset.add_assoc]
    exact h₁.append h₂

theorem swap (H : Bank) (U V : Guard) (h : ok v (H+↑U) ↔ ok v (H+↑V)) :
    Runs v (H+↑U) (V.map enter ++ U.map leave) (H+↑V) [] := by
  have i := install_all (H+↑U) V (v := v) (fun ho => (ok_list _).mp ((ok_add _ _).mp (h.mp ho)).2)
  have r := remove_all (H+↑V) U (v := v) (fun ho => (ok_list _).mp ((ok_add _ _).mp (h.mpr ho)).2)
  rw [show (H+↑U+↑V) = (H+↑V+↑U) by ac_rfl] at i
  exact i.append r

def writesV (Q : List Gate) :=
  Q.flatMap fun g => [enter (wr g,false),leave (zr g.1,true),.center (wr g) g.1 false]

theorem single (hv : v 0 = false) (H : Guard) (g : Gate) (Q : List Gate) :
    Runs v (↑H+↑(zeros (g::Q))) (writesV [g]) (↑(H ++ [(wr g,true)])+↑(zeros Q))
      [writeCenter H g Q] := by
  let B : Bank := ↑H + ↑(zeros Q)
  let c := writeCenter H g Q
  have hs : Runs v (B + {(zr g.1,true)}) [enter (wr g,false),leave (zr g.1,true)]
      (B + {(wr g,false)}) [] := by
    apply swap B [(zr g.1,true)] [(wr g,false)]
    simp only [Multiset.coe_singleton,ok_add,ok_one,wr_old hv]
    simp [Steps.eval,zr,SelectorBlock.new,SelectorBlock.old,Block.read,Pairing.Script.hot,hv]
  have hc : start c = B + {(wr g,false)} := by
    simp only [start,c,writeCenter,B,←Multiset.coe_add]
  have he : stop c = ↑(H ++ [(wr g,true)])+↑(zeros Q) := by
    simp only [stop,c,writeCenter,←Multiset.coe_add,Multiset.coe_singleton,Bool.not_false]
    ac_rfl
  have h := Runs.center (v := v) c
  rw [hc,he] at h
  rw [show zeros (g::Q) = (zr g.1,true)::zeros Q from rfl,cons,
    Multiset.add_comm ({(zr g.1,true)} : Bank),←Multiset.add_assoc]
  exact hs.append h

theorem runs_writes (hv : v 0 = false) (H : Guard) (Q : List Gate) :
    Runs v (↑H+↑(zeros Q)) (writesV Q) (↑H+↑(mains Q)) (writes H Q) := by
  induction Q generalizing H with
  | nil => exact .nil _
  | cons g Q ih =>
    have h := (single hv H g Q).append (ih (H++[(wr g,true)]))
    rw [←Multiset.coe_add,Multiset.coe_singleton,Multiset.add_assoc] at h
    rw [show mains (g::Q) = (wr g,true)::mains Q from rfl,cons]
    exact h

end SmithOdd.Short.Visits
