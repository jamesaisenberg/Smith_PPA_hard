module

public import ShortSlots

@[expose] public section

/-! Slot-labelled execution of the exact same compact visit schedule. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits
open Pairing.Net (Gate names)
variable (M : Networks) (z : Known)

def X : Node := (0,beginX M z)
def L : Node := (1,check M z)
def C : Node := (2,finishC M z)
def V : Node := (3,veto M z)
def Y : Node := (4,chooseY M z)

def reg (sx sy sv sl sc : Option Bool) :=
  row (X M z) sx + row (Y M z) sy + row (V M z) sv + row (L M z) sl + row (C M z) sc

abbrev on : Option Bool := some true
abbrev pre : Option Bool := some false
abbrev off : Option Bool := none

def initial := reg M z pre off off on off + before (F M z) + dormant (G0 M z) + after (LG M z)
def final := reg M z off off off off pre + before (G M z) + dormant (F0 M z) + after (RG M z)

def pFront :=
  [turn (X M z) (x M z) false,load (Y M z) false,drop (X M z) true,
   turn (Y M z) (y M z) false,load (V M z) false,turn (V M z) 0 false]

def pSwitch :=
  [load (C M z) true] ++ ((G0 M z).map fun g => load (writer g) true) ++
  ((F0 M z).map fun g => drop (writer g) true) ++
  [drop (Y M z) true,drop (V M z) true,drop (L M z) true]

def program :=
  pFront M z ++ (F M z).flatMap gateJob ++ pSwitch M z ++
  reverseJobs (turn (C M z) 1 false :: (G M z).flatMap gateJob)

theorem erase_sweep (Q : List Gate) :
    (Q.flatMap gateJob).map Prod.snd = writesV Q := by
  induction Q with
  | nil => rfl
  | cons g Q ih =>
    rw [List.flatMap_cons,List.map_append,ih]
    rfl

theorem erase : (program M z).map Prod.snd = script M z := by
  have hp (q : List Job) : (reverseJobs q).map Prod.snd = reverse (q.map Prod.snd) := by
    simp only [reverseJobs,reverse,List.map_reverse,List.map_map]; rfl
  have hm : (pSwitch M z).map Prod.snd = Visits.middle M z := by
    simp only [pSwitch,Visits.middle,removeChecks,addChecks,mains,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.append_assoc]
    rfl
  rw [program,List.map_append,List.map_append,List.map_append,hp,List.map_cons,
    erase_sweep,erase_sweep,hm]; rfl

theorem first :
    Exec (reg M z pre off off on off) (pFront M z) (reg M z off on on on off) := by
  have h := ((Exec.turn (X M z) (x M z) false).both (.load (Y M z) false)).append
    ((Exec.drop (X M z) true).both (.turn (Y M z) (y M z) false))
  have hv := (Exec.load (V M z) false).append (.turn (V M z) 0 false)
  exact ((h.both hv).frame _).frame _

theorem switch :
    Exec (reg M z off on on on off + after (F0 M z) + dormant (G0 M z))
      (pSwitch M z)
      (reg M z off off off off on + dormant (F0 M z) + after (G0 M z)) := by
  have hd := ((Exec.drop (Y M z) true).both (.drop (V M z) true)).both (.drop (L M z) true)
  have h := (((Exec.load (C M z) true).both (enter_all (G0 M z))).both
    (leave_all (F0 M z))).both hd
  convert h.frame (row (X M z) off + bank blanker off (F0 M z) + bank blanker off (G0 M z))
    using 1 <;> simp only [reg,dormant,after,pSwitch,on,off] <;> ac_rfl

theorem occupancy : Exec (initial M z) (program M z) (final M z) := by
  let shared := after (LG M z) + after (RG M z)
  have h₁ := (((first M z).both (sweep (F M z))).frame (dormant (G0 M z))).frame (after (LG M z))
  have h₂ := (switch M z).frame shared
  have h₃ := ((((Exec.turn (C M z) 1 false).left
    (row (X M z) off + row (Y M z) off + row (V M z) off + row (L M z) off)).both
    (sweep (G M z))).frame (dormant (F0 M z))).frame (after (RG M z))
  have he₁ : reg M z off on on on off + after (F M z) + dormant (G0 M z) + after (LG M z) =
      reg M z off on on on off + after (F0 M z) + dormant (G0 M z) + shared := by
    simp only [shared,after,F,bank_append]; ac_rfl
  have he₂ : reg M z off off off off on + dormant (F0 M z) + after (G0 M z) + shared =
      reg M z off off off off on + after (G M z) + dormant (F0 M z) + after (RG M z) := by
    simp only [shared,after,G,bank_append]; ac_rfl
  rw [←he₁,he₂] at h₂
  exact (h₁.append h₂).append h₃.rev

end SmithOdd.Short.Slots
