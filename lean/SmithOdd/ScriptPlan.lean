module
public import SmithOdd.Script

/-! The array of instructions yields a legal plan. Only the equivalence
of adjacent logical predicates is needed for soundness. -/
@[expose] public section
namespace SmithOdd.Pairing.Script
open Block Schedule

variable {L P R : List Step} {t : Step} {j N : ℕ} {v : Setting} {A : ArraySpec}

theorem index_mem {i : ℕ} {C : List Spec} :
    i ∈ index j C ↔ j ≤ i ∧ i < j+C.length := by
  simp only [index,List.mem_range']
  exact ⟨by rintro ⟨_,_,_⟩; omega,fun _ => ⟨i-j,by omega,by omega⟩⟩

theorem prepared {C : List Spec} (h : j+C.length ≤ N) :
    Prepared (Grid.domain N) (Block.table A) (index j C) :=
  ⟨List.nodup_range',fun _ hi => lt_of_lt_of_le (index_mem.mp hi).2 h,fun _ _ => Block.good _ _⟩

theorem coherent (j : ℕ) (t : Step) (R : List Step)
    (h : j+(chunk t).length+(next R).length ≤ N) :
    Coherent (Grid.domain N) (Block.table A) (emit j t R) := by
  rw [length_chunk] at h
  refine ⟨?_,Block.good _ _,prepared ?_,prepared ?_,prepared ?_,?_,?_,?_,?_⟩
  all_goals try simp only [main,emit,old,new,guards,Grid.domain,index_mem,length_chunk]
  all_goals omega

def terminal (L : List Step) := index (offset L) [stop]

theorem sequence (h : j+size L ≤ N) :
    Sequence (Grid.domain N) (Block.table A) (index j (next L)) (eventsFrom j L)
      (index (j+offset L) [stop]) := by
  induction L generalizing j with
  | nil =>
    simp only [eventsFrom,next,List.length_nil,List.range_zero,List.map_nil,offset,
      List.flatMap_nil,Nat.add_zero]
    exact .nil _
  | cons t R ih =>
    have hl : size (t :: R) = (chunk t).length + size R := by
      simp [size,layout]
    rw [hl] at h
    have hn : (next R).length ≤ size R := by
      obtain ⟨U,hu⟩ := layout_prefix R
      simp [size,hu]
    have ho : j+offset (t :: R) = j+(chunk t).length + offset R := by
      simp [offset,Nat.add_assoc]
    rw [events_cons,ho]
    exact .cons (coherent j t R (by omega)) (ih (by omega))

def plan (hne : L ≠ []) :
    Plan (Grid.width (size L)) (Grid.initial (size L)) (Grid.domain (size L))
      (Block.table (blocks L)) Grid.address (events L) where
  initial := Grid.ready (Block.starts _ _)
  first := index 0 (next L)
  last := terminal L
  prepared := by
    obtain ⟨U,he⟩ := layout_prefix L
    apply Script.prepared
    simp [size,he]
  coherent := by
    simpa only [Nat.zero_add,terminal,events] using
      (sequence (A := blocks L) (N := size L) (L := L) (j := 0) (by omega))
  nonempty := by simpa [← List.length_pos_iff,events_length] using hne

def ListOK (A : ArraySpec) (v : Setting) := listPass (judgeAt A v) (Block.table A)

theorem lookup_eq {L : List Spec} (P : List Spec) (c : Spec) (R : List Spec)
    (h : L = P ++ c :: R) : atSlot L P.length = c := by
  simp [h,atSlot,List.getD_eq_getElem?_getD]

theorem index_iff {L : List Spec} (P C R : List Spec) (h : L = P ++ C ++ R) :
    ListOK (atSlot L) v (index P.length C) ↔ Pass v C := by
  simp only [ListOK,listPass,Block.accepts]
  constructor
  · intro he c hc
    obtain ⟨X,Y,hxy⟩ := List.mem_iff_append.mp hc
    have hm : (P ++ X).length ∈ index P.length C := by
      rw [index_mem,hxy]; simp
    have hx := he _ hm
    rw [lookup_eq (P ++ X) c (Y ++ R) (by simp [h,hxy])] at hx
    exact hx
  · intro he i hi
    have hm := index_mem.mp hi
    have hk : i-P.length < C.length := by omega
    have hg : (P ++ C.take (i-P.length)).length = i := by simp; omega
    have hx : L = P ++ C.take (i-P.length) ++ C[i-P.length] :: C.drop (i-P.length+1) ++ R := by
      rw [← List.drop_eq_getElem_cons hk,List.append_assoc P,List.take_append_drop,h]
    have ha := lookup_eq (P ++ C.take (i-P.length)) C[i-P.length] (C.drop (i-P.length+1) ++ R)
      (L := L) (by rw [← List.cons_append,← List.append_assoc]; exact hx)
    rw [hg] at ha
    rw [ha]
    exact he _ (List.getElem_mem hk)


theorem index_slot {L : List Spec} (P C R : List Spec) (h : L = P ++ C ++ R)
    {i : ℕ} (hi : i ∈ index P.length C) : atSlot L i ∈ C := by
  have hm := index_mem.mp hi
  have hk : i-P.length < C.length := by omega
  have hg : (P ++ C.take (i-P.length)).length = i := by simp; omega
  have hx : L = P ++ C.take (i-P.length) ++ C[i-P.length] :: C.drop (i-P.length+1) ++ R := by
    rw [← List.drop_eq_getElem_cons hk,List.append_assoc P,List.take_append_drop,h]
  have ha := lookup_eq (P ++ C.take (i-P.length)) C[i-P.length] (C.drop (i-P.length+1) ++ R)
    (L := L) (by rw [← List.cons_append,← List.append_assoc]; exact hx)
  rw [hg] at ha
  rw [ha]
  exact List.getElem_mem hk

theorem main_slot (h : L = P ++ t :: R) :
    blocks L (main (emit (offset P) t R)) = op t := by
  have hx := lookup_eq (P.flatMap chunk ++ boundary t ++ guard t) (op t) (layout R)
    (L := layout L) (by simp [h,layout,chunk])
  simp only [List.length_append] at hx
  exact hx

theorem guard_slot (h : L = P ++ t :: R) {i : ℕ}
    (hi : i ∈ guards (emit (offset P) t R)) : blocks L i ∈ guard t := by
  exact index_slot (P.flatMap chunk ++ boundary t) (guard t) (op t :: layout R)
    (by simp [h,layout,chunk]) (by rw [List.length_append]; exact hi)

theorem old_iff (h : L = P ++ t :: R) :
    ListOK (blocks L) v (old (emit (offset P) t R)) ↔ Before v t := by
  rw [← boundary_iff]
  exact index_iff (P.flatMap chunk) (boundary t) (guard t ++ op t :: layout R)
    (by simp [h,layout,chunk])

theorem new_iff (h : L = P ++ t :: R) :
    ListOK (blocks L) v (new (emit (offset P) t R)) ↔ Start v R := by
  obtain ⟨U,hu⟩ := layout_prefix R
  have hx := index_iff (v := v) (P.flatMap chunk ++ chunk t) (next R) U (L := layout L)
    (by rw [h,layout_split,hu]; simp only [List.append_assoc])
  rw [List.length_append,next_iff] at hx
  exact hx

theorem predicate_iff (h : L = P ++ t :: R) (s : Bool) :
    predicate (judgeAt (blocks L) v) (Block.table (blocks L)) (emit (offset P) t R) s ↔
      At v t s := by
  have hx := index_iff (v := v) (P.flatMap chunk ++ boundary t) (guard t) (op t :: layout R)
    (L := layout L) (by simp [h,layout,chunk])
  rw [List.length_append] at hx
  rw [predicate,Block.accepts,main_slot h]
  exact and_congr hx Iff.rfl

theorem event_iff (h : L = P ++ t :: R) (hj : Joins v L) :
    changed (judgeAt (blocks L) v) (Block.table (blocks L)) (emit (offset P) t R) ↔
      Difference v t := by
  unfold changed Difference
  exact not_congr (iff_congr (old_iff h) ((new_iff h).trans (hj P t R h).symm))

theorem correct (h : L = P ++ t :: R) (hj : Joins v L) :
    Correct (judgeAt (blocks L) v) (Block.table (blocks L)) (emit (offset P) t R) :=
  ⟨(old_iff h).trans (predicate_iff h (reverse t)).symm,
   (new_iff h).trans ((hj P t R h).symm.trans (predicate_iff h (!reverse t)).symm)⟩

theorem initial_iff (hn : L ≠ []) :
    ListOK (blocks L) v (plan hn).first ↔ Start v L := by
  obtain ⟨U,hu⟩ := layout_prefix L
  exact (index_iff (v := v) [] (next L) U (L := layout L) hu).trans (next_iff _ _)

theorem final_false (hn : L ≠ []) : ¬ ListOK (blocks L) v (plan hn).last := by
  have he := index_iff (v := v) (L.flatMap chunk) [stop] [] (L := layout L)
    (by simp [layout])
  exact fun h => (show ¬ Pass v [stop] by simp [Pass,stop,Block.choice,eval]) (he.mp h)


theorem reflect {A B : List Event} {q : Event} (he : events L = A ++ q :: B) :
    ∃ P t R, L = P ++ t :: R ∧ A.length = P.length ∧ q = emit (offset P) t R := by
  have hh := events_length L
  rw [he,List.length_append,List.length_cons] at hh
  have hlt : A.length < L.length := by omega
  let P := L.take A.length
  let t := L[A.length]
  let R := L.drop (A.length+1)
  have h : L = P ++ t :: R := by
    unfold P t R; rw [← List.drop_eq_getElem_cons hlt,List.take_append_drop]
  have hp : A.length = P.length := by simp [P,hlt.le]
  obtain ⟨X,Y,hxy,hl⟩ := events_split P t R
  rw [← h] at hxy
  have hax : A = X := by
    have e := congrArg (List.take A.length) (he.symm.trans hxy)
    rw [List.take_left,show A.length = X.length from hp.trans hl.symm,List.take_left] at e
    exact e
  rw [hax] at he
  exact ⟨P,t,R,h,hp,(List.cons.inj (List.append_cancel_left (he.symm.trans hxy))).1⟩

theorem all_correct (hj : Joins v L) :
    ∀ q ∈ events L, Correct (judgeAt (blocks L) v) (Block.table (blocks L)) q := by
  intro q hq
  obtain ⟨A,B,he⟩ := List.mem_iff_append.mp hq
  obtain ⟨P,t,R,h,_,rfl⟩ := reflect he
  exact correct h hj

end SmithOdd.Pairing.Script
