module
public import SmithOdd.MixedGrid
public import SmithOdd.HubOutcome

/-! The selector replaces the main operation of the second event.
Drop the first guard in this event only. Its old list still checks A. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open Pairing.Script

def replace (N : ℕ) (q : Schedule.Event) : Schedule.Event :=
  (old q,(guards q).tail,N,rev q,new q)

def install (N : ℕ) : List Schedule.Event → List Schedule.Event
  | p :: q :: r => p :: replace N q :: r
  | q => q

variable {N : ℕ} {A : ArraySpec} {p q : Schedule.Event} {R : List Schedule.Event} {L K : Keys}

theorem prepared (h : Prepared (Grid.domain N) (Block.table A) L) :
    Prepared (domain N) (routes N A) L :=
  ⟨h.nodup,fun i hi => Nat.le_of_lt (h.domain i hi),fun i _ => good N A i⟩

theorem lift_event (h : Coherent (Grid.domain N) (Block.table A) q) :
    Coherent (domain N) (routes N A) q :=
  ⟨Nat.le_of_lt h.atMain,good _ _ _,prepared h.tests,prepared h.before,prepared h.after,
    h.outside,h.left,h.right,h.fresh⟩

theorem replace_event (h : Coherent (Grid.domain N) (Block.table A) q) :
    Coherent (domain N) (routes N A) (replace N q) := by
  refine ⟨le_rfl,good _ _ _,?_,prepared h.before,prepared h.after,?_,?_,?_,?_⟩
  · change Prepared _ _ (guards q).tail
    have ht := prepared h.tests
    cases hg : guards q with
    | nil => exact ⟨List.nodup_nil,by simp,by simp⟩
    | cons i R => rw [hg] at ht; exact ht.tail
  · exact fun hh => Nat.lt_irrefl N (h.tests.domain _ (List.mem_of_mem_tail hh))
  · exact fun hh => Nat.lt_irrefl N (h.before.domain _ hh)
  · exact fun hh => Nat.lt_irrefl N (h.after.domain _ hh)
  · exact fun i hi => h.fresh i (List.mem_of_mem_tail hi)

theorem lift_sequence (h : Sequence (Grid.domain N) (Block.table A) L R K) :
    Sequence (domain N) (routes N A) L R K := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (lift_event h) ih

theorem installed (h : Sequence (Grid.domain N) (Block.table A) L R K) :
    Sequence (domain N) (routes N A) L (install N R) K := by
  have tail {U : Keys} {Q : List Schedule.Event} (s : Sequence (Grid.domain N) (Block.table A) U Q K) :
      Sequence (domain N) (routes N A) U
        (match Q with | [] => [] | t :: r => replace N t :: r) K := by
    cases s with
    | nil => exact .nil _
    | cons hq s => exact .cons (replace_event hq) (lift_sequence s)
  cases h with
  | nil => exact .nil _
  | @cons p Q _ hp h =>
    have hs := tail h
    cases Q <;> exact .cons (lift_event hp) hs

def plan (P : Plan (Grid.width N) (Grid.initial N) (Grid.domain N)
    (Block.table A) Grid.address R) :
    Plan (width N) (initial N) (domain N) (routes N A) (address N) (install N R) where
  initial := ready N A
  first := P.first
  last := P.last
  prepared := prepared P.prepared
  coherent := installed P.coherent
  nonempty := by
    have hn := P.nonempty
    cases R with
    | nil => contradiction
    | cons p Q => cases Q <;> simp [install]

variable {v : Setting} {I : Inputs}

theorem tests (h : Prepared (Grid.domain N) (Block.table A) L) :
    listPass (test N A I v) (routes N A) L ↔ ListOK A v L := by
  simp only [ListOK,listPass]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  exact by rw [ordinary_test (h.domain i hi),ordinary (h.domain i hi)]

theorem predicate_eq (h : Coherent (Grid.domain N) (Block.table A) q) (b : Bool) :
    predicate (test N A I v) (routes N A) q b ↔ predicate (judgeAt A v) (Block.table A) q b := by
  rw [predicate,predicate,tests h.tests,ordinary_test h.atMain,ordinary h.atMain]
  rfl

theorem correct (h : Coherent (Grid.domain N) (Block.table A) q)
    (hc : Correct (judgeAt A v) (Block.table A) q) :
    Correct (test N A I v) (routes N A) q :=
  ⟨(tests h.before).trans (hc.before.trans (predicate_eq h _).symm),
    (tests h.after).trans (hc.after.trans (predicate_eq h _).symm)⟩

variable {S P U : List Step} {t : Step}

theorem regular_at (h : S = P ++ t :: U) :
    Coherent (Grid.domain (Script.size S)) (Block.table (blocks S)) (emit (offset P) t U) := by
  have hn : S ≠ [] := by simp [h]
  obtain ⟨X,Y,he,_⟩ := events_split P t U
  rw [← h] at he
  have hc : Sequence (Grid.domain (Script.size S)) (Block.table (blocks S))
      (index 0 (next S)) (events S) (terminal S) := (Script.plan hn).coherent
  rw [he] at hc
  exact hc.split.2.1

theorem regular_correct (h : S = P ++ t :: U) (hj : After v t ↔ Start v U) :
    Correct (test (Script.size S) (blocks S) I v) (routes (Script.size S) (blocks S))
      (emit (offset P) t U) :=
  correct (regular_at h)
    ⟨(old_iff h).trans (predicate_iff h (reverse t)).symm,
      (new_iff h).trans (hj.symm.trans (predicate_iff h (!reverse t)).symm)⟩

theorem revised_guard (h : S = P ++ t :: U) {a : Spec} {C : List Spec}
    (hg : Script.guard t = a :: C) :
    listPass (test (Script.size S) (blocks S) I v) (routes (Script.size S) (blocks S))
      (guards (replace (Script.size S) (emit (offset P) t U))) ↔ Pass v C := by
  have hp : Prepared (Grid.domain (Script.size S)) (Block.table (blocks S))
      (guards (replace (Script.size S) (emit (offset P) t U))) := by
    have he := (regular_at h).tests
    change Prepared _ _ (guards (emit (offset P) t U)).tail
    cases hw : guards (emit (offset P) t U) with
    | nil => exact ⟨List.nodup_nil,by simp,by simp⟩
    | cons i R => rw [hw] at he; exact he.tail
  rw [tests hp]
  have he := index_iff (v := v) (P.flatMap chunk ++ boundary t ++ [a]) C (op t :: layout U)
    (L := layout S) (by simp [h,layout,chunk,hg])
  simp only [List.length_append,List.length_cons,List.length_nil] at he
  change ListOK _ _ (index (offset P + (boundary t).length) (Script.guard t)).tail ↔ _
  rw [hg,index,List.length_cons,List.range'_succ]
  exact he

theorem last_false (h : S ≠ []) :
    ¬ listPass (test (Script.size S) (blocks S) I v) (routes (Script.size S) (blocks S))
      (plan (Script.plan h)).last := by
  have hp := (Script.plan h).coherent.final (Script.plan h).nonempty
  exact fun hh => final_false (v := v) h ((tests hp).mp hh)

theorem first_iff (h : S ≠ []) :
    listPass (test (Script.size S) (blocks S) I v) (routes (Script.size S) (blocks S))
      (plan (Script.plan h)).first ↔ Start v S :=
  (tests (Script.plan h).prepared).trans (initial_iff h)

end SmithOdd.Undirected.MixedGrid
