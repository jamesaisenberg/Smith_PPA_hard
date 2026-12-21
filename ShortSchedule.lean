module

public import ShortVisits

@[expose] public section

/-! A concrete list of visits for the entire folded computation. The middle
exchange leaves the two circuits in place. In particular the backward leg
starts with all the same physical tests for the two circuit equations. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Steps
open Pairing.Net (Gate names)

variable (M : Networks) (z : Known) {v : Setting}

def front : List Action :=
  [fire (cx M z), enter (chooseY M z,false), leave (beginX M z,true),
   fire (cy M z), enter (veto M z,false), fire (cv M z)]

def removeChecks : Guard :=
  mains (F0 M z) ++ [(chooseY M z,true),(veto M z,true),(check M z,true)]
def addChecks : Guard := (finishC M z,true) :: mains (G0 M z)
def middle := (addChecks M z).map enter ++ (removeChecks M z).map leave

def script :=
  front M z ++ writesV (F M z) ++ middle M z ++
    reverse (fire (cc M z) :: writesV (G M z))

theorem runs_front (hv : v 0 = false) :
    Runs v (start (cx M z)) (front M z) (↑(away M z)+↑(zeros (F M z)))
      [cx M z,cy M z,cv M z] := by
  have hx : Runs v (stop (cx M z)) [enter (chooseY M z,false),leave (beginX M z,true)]
      (start (cy M z)) [] := by
    apply swap (↑(source M z)) [(beginX M z,true)] [(chooseY M z,false)]
    simp only [Multiset.coe_singleton,ok_add,ok_list,ok_one]
    exact (testX M z hv).2
  have hy : Runs v (stop (cy M z)) [enter (veto M z,false)] (start (cv M z)) [] := by
    simp only [stop,cy,start,cv,cons,Bool.not_false]
    rw [Multiset.add_comm ({(chooseY M z,true)} : Bank)]
    exact .install (safe (fun _ => by
      simp [Steps.eval,veto,Block.read,SelectorBlock.old,Pairing.Script.hot,
        Pairing.Script.cold,hv]))
  have hz : stop (cv M z) = ↑(away M z)+↑(zeros (F M z)) := by
    simp only [stop,cv,source,away,←Multiset.coe_add,cons,Multiset.coe_singleton,
      Bool.not_false]
    ac_rfl
  rw [←hz]
  exact ((((Runs.center (cx M z)).append hx).append (.center (cy M z))).append hy).append
    (.center (cv M z))

theorem runs_middle (hv : v 0 = false) :
    Runs v (↑(away M z)+↑(mains (F M z))) (middle M z)
      (↑(back M z)+↑(mains (G M z))) [] := by
  let fixed : Bank := ↑(mains (LG M z)) + ↑(mains (RG M z))
  have hl : ↑(away M z)+↑(mains (F M z)) = fixed + ↑(removeChecks M z) := by
    simp only [fixed,away,removeChecks,mains,F,List.map_append,←Multiset.coe_add,
      cons,Multiset.coe_singleton]
    ac_rfl
  have hr : ↑(back M z)+↑(mains (G M z)) = fixed + ↑(addChecks M z) := by
    simp only [fixed,back,addChecks,mains,G,List.map_append,←Multiset.coe_add,cons]
    ac_rfl
  rw [hl,hr]
  apply swap
  rw [←hl,←hr]
  simp only [ok_add,ok_list,ready_mains hv]
  exact shared M z hv

theorem runs_last (hv : v 0 = false) :
    Runs v (start (cc M z)) (fire (cc M z) :: writesV (G M z))
      (↑(back M z)+↑(mains (G M z))) (cc M z :: writes (back M z) (G M z)) := by
  have h : stop (cc M z) = ↑(back M z)+↑(zeros (G M z)) := by
    simp only [stop,cc,back,←Multiset.coe_add,cons,Bool.not_false]
    ac_rfl
  have c := Runs.center (v := v) (cc M z)
  rw [h] at c
  exact c.append (runs_writes hv _ _)

/-- Every noncentral visit is prefix-safe on every tape. All centers, their
directions, targets, and active guards agree with the specification. -/
theorem verified (hv : v 0 = false) :
    Runs v (start (cx M z)) (script M z) (start (cc M z)) (run M z) := by
  have h := (((runs_front M z hv).append (runs_writes hv _ _)).append
    (runs_middle M z hv)).append (runs_last M z hv).backwards
  simpa only [script,Steps.run,List.cons_append,List.nil_append,List.append_nil] using h

end SmithOdd.Short.Visits
