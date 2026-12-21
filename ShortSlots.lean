module

public import ShortCost

@[expose] public section

/-! Physical block identity is separate from its four literal inputs. In
particular a gate and its zero test are distinct even if their input lists
happen to agree. The slot keys are translated to dense physical addresses
by position in the allocation table. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits
open Pairing.Net (Gate names)

abbrev Node := ℕ × Sel
abbrev Cell := Node × Option Bool
abbrev State := Multiset Cell
abbrev Job := ℕ × Action

def mainKey (i : ℕ) := 5 + 2*i
def zeroKey (i : ℕ) := 6 + 2*i
def writer (g : Gate) : Node := (mainKey g.1,wr g)
def blanker (g : Gate) : Node := (zeroKey g.1,zr g.1)

def row (n : Node) (s : Option Bool) : State := {(n,s)}
def load (n : Node) (d : Bool) : Job := (n.1,enter (n.2,d))
def drop (n : Node) (d : Bool) : Job := (n.1,leave (n.2,d))
def turn (n : Node) (i : ℕ) (d : Bool) : Job := (n.1,.center n.2 i d)
def backJob (j : Job) : Job := (j.1,inv j.2)
def reverseJobs (p : List Job) := p.reverse.map backJob

/-- Every command must address an allocated slot in exactly the expected
state. The frame rule carries all other slots along without modification. -/
inductive Exec : State → List Job → State → Prop
  | nil (H : State) : Exec H [] H
  | append {H J K : State} {p q : List Job} : Exec H p J → Exec J q K → Exec H (p++q) K
  | frame {H J : State} {p : List Job} : Exec H p J → (K : State) → Exec (H+K) p (J+K)
  | load (n : Node) (d : Bool) : Exec (row n none) [load n d] (row n (some d))
  | drop (n : Node) (d : Bool) : Exec (row n (some d)) [drop n d] (row n none)
  | turn (n : Node) (i : ℕ) (d : Bool) :
      Exec (row n (some d)) [turn n i d] (row n (some (!d)))

variable {H J K L : State} {p q : List Job}

theorem Exec.rev (h : Exec H p J) : Exec J (reverseJobs p) H := by
  induction h with
  | nil => exact .nil _
  | append _ _ h₁ h₂ =>
    simp only [reverseJobs,List.reverse_append,List.map_append]
    exact h₂.append h₁
  | frame _ K ih => exact ih.frame K
  | load n d => exact .drop n d
  | drop n d => exact .load n d
  | turn n i d => cases d <;> exact .turn _ _ _

theorem Exec.both (h : Exec H p J) (g : Exec K q L) :
    Exec (H+K) (p++q) (J+L) := by
  apply (h.frame _).append
  rw [Multiset.add_comm J,Multiset.add_comm J]
  exact g.frame _

theorem Exec.left (h : Exec H p J) (K : State) : Exec (K+H) p (K+J) := by
  rw [Multiset.add_comm K,Multiset.add_comm K]
  exact h.frame _

def bank (b : Gate → Node) (s : Option Bool) (Q : List Gate) : State :=
  ↑(Q.map fun g => (b g,s))

theorem bank_cons (b : Gate → Node) (s : Option Bool) (g : Gate) (Q : List Gate) :
    bank b s (g::Q) = row (b g) s + bank b s Q := by
  rw [row,Multiset.singleton_add]; rfl

theorem bank_append (b : Gate → Node) (s : Option Bool) (Q R : List Gate) :
    bank b s (Q++R) = bank b s Q + bank b s R := by
  simp only [bank,List.map_append,Multiset.coe_add]

theorem enter_all (Q : List Gate) : Exec (bank writer none Q)
    (Q.map fun g => load (writer g) true) (bank writer (some true) Q) := by
  induction Q with
  | nil => exact .nil _
  | cons g Q ih => rw [bank_cons,bank_cons]; exact (Exec.load _ _).both ih

theorem leave_all (Q : List Gate) : Exec (bank writer (some true) Q)
    (Q.map fun g => drop (writer g) true) (bank writer none Q) := by
  induction Q with
  | nil => exact .nil _
  | cons g Q ih => rw [bank_cons,bank_cons]; exact (Exec.drop _ _).both ih

def before (Q : List Gate) := bank writer none Q + bank blanker (some true) Q
def after (Q : List Gate) := bank writer (some true) Q + bank blanker none Q
def dormant (Q : List Gate) := bank writer none Q + bank blanker none Q

def gateJob (g : Gate) :=
  [load (writer g) false,drop (blanker g) true,turn (writer g) g.1 false]

theorem one (g : Gate) :
    Exec (row (writer g) none + row (blanker g) (some true)) (gateJob g)
      (row (writer g) (some true) + row (blanker g) none) :=
  ((Exec.load (writer g) false).both (.drop (blanker g) true)).append
    ((Exec.turn (writer g) g.1 false).frame _)

theorem sweep (Q : List Gate) : Exec (before Q) (Q.flatMap gateJob) (after Q) := by
  induction Q with
  | nil => exact .nil _
  | cons g Q ih =>
    rw [List.flatMap_cons]
    convert (one g).both ih using 1 <;>
      simp only [before,after,bank_cons] <;> ac_rfl

def table (M : Networks) (z : Known) : List Node :=
  [(4,chooseY M z),(0,beginX M z),(1,check M z),(2,finishC M z),(3,veto M z)] ++
  (F M z ++ G M z).map writer ++ (F M z ++ G M z).map blanker

variable (M : Networks) (z : Known)

theorem table_eq : (table M z).map Prod.snd = blocks M z := by
  simp only [table,blocks,List.map_append,List.map_map,names]; rfl

theorem gate_keys : (names (F M z ++ G M z)).Nodup := by
  have h := Steps.unique M z
  rw [centers_eq,←totalL] at h
  have hn := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp h).2).2).2
  rw [List.reverse_cons,←List.append_assoc] at hn
  rw [Record.names_append,List.nodup_append]
  have ht := List.nodup_append.mp hn.of_append_left
  refine ⟨ht.1,List.nodup_reverse.mp ht.2.1,fun a ha b hb => ?_⟩
  exact ht.2.2 a ha b (List.mem_reverse.mpr hb)

theorem table_keys : ((table M z).map Prod.fst).Nodup := by
  let Q := names (F M z ++ G M z)
  have h : Q.Nodup := gate_keys M z
  have hw := h.map (f := mainKey) (by intro i j he; unfold mainKey at he; omega)
  have hb := h.map (f := zeroKey) (by intro i j he; unfold zeroKey at he; omega)
  simp only [table,List.map_append,List.map_map]
  rw [← List.map_append,← List.map_append]
  have hwq : (F M z ++ G M z).map (Prod.fst ∘ writer) = Q.map mainKey := by simp only [Q,names,List.map_map]; rfl
  have hbq : (F M z ++ G M z).map (Prod.fst ∘ blanker) = Q.map zeroKey := by simp only [Q,names,List.map_map]; rfl
  rw [hwq,hbq]
  change ([4,0,1,2,3] ++ Q.map mainKey ++ Q.map zeroKey).Nodup
  have hm : (Q.map mainKey ++ Q.map zeroKey).Nodup := by
    refine List.nodup_append.mpr ⟨hw,hb,?_⟩
    simp only [List.forall_mem_map,mainKey,zeroKey]
    intros
    omega
  have hn : ∀ i ∈ Q.map mainKey ++ Q.map zeroKey, 5 ≤ i := by
    simp only [List.forall_mem_append,List.forall_mem_map,mainKey,zeroKey]
    constructor <;> intros <;> omega
  rw [List.append_assoc [4,0,1,2,3],List.nodup_append]
  refine ⟨by decide,hm,?_⟩
  · intro i hi j hj
    have := hn j hj
    simp at hi
    omega

def addr (i : ℕ) := ((table M z).map Prod.fst).idxOf i
def left (i : ℕ) := 2 + 26 * addr M z i
def right (i : ℕ) := left M z i + 26

theorem addr_inj {i j : ℕ} (hi : i ∈ (table M z).map Prod.fst)
    (he : addr M z i = addr M z j) : i = j := (List.idxOf_inj hi).mp he

theorem addr_lookup (n : Node) (hn : n ∈ table M z) :
    (table M z)[addr M z n.1]? = some n := by
  have h := List.getElem?_idxOf (List.mem_map_of_mem (f := Prod.fst) hn)
  rw [List.getElem?_map] at h
  obtain ⟨m,hm,he⟩ := Option.map_eq_some_iff.mp h
  exact hm.trans (congrArg some (List.inj_on_of_nodup_map (table_keys M z)
    (List.mem_of_getElem? hm) hn he))

theorem separated {i j : ℕ} (h : i ≠ j) (hi : i ∈ (table M z).map Prod.fst)
    (hj : j ∈ (table M z).map Prod.fst) :
    right M z i ≤ left M z j ∨ right M z j ≤ left M z i := by
  have hne := mt (addr_inj M z hi (j := j)) h
  have _ := hj
  unfold right left
  omega

end SmithOdd.Short.Slots
