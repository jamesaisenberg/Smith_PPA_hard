module
public import SmithOdd.HubJudgement

/-! From the visit property to a classification of every root exit. The
property concerns a single region, with its two entry and exit moves. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Function Network

variable {D : ℕ → Prop} {F : Judge} {T : Table} {P : Prop} {L : Keys}
    {s t u : Bank} {i n k : ℕ} {J K : Jobs} {q : Event} {B : Address} {W C A : Wiring}
    {H : Wiring → Prop} {j : Job}

/-- H is the global test. One visit preserves the conjunction of the
tests for all untouched blocks, substituting only the local row visited. -/
structure Realizes (n : ℕ) (D : ℕ → Prop) (B : Address) (F : Judge) (H : Wiring → Prop) : Prop where
  rest : ∀ {W s}, Ready n D B s W → (H W ↔ Accepts D F s)
  visit : ∀ {W s} (j : Job), Ready n D B s W → D j.1 →
    legalWord (s j.1) j.2 = true → ∀ k,
    H (stateAt W (compile W (call B j)) k) ↔
      Accepts D F (update s j.1 (stateAt (s j.1) j.2 (k-2)))

theorem at_left (hk : k ≤ A.length) : stateAt W (A ++ C) k = stateAt W A k := by
  rw [stateAt,List.take_append_of_le_length hk]
  rfl

theorem at_right (hk : A.length ≤ k) :
    stateAt W (A ++ C) k = stateAt (A.foldl step W) C (k-A.length) := by
  rw [stateAt,List.take_append,List.take_of_length_le hk,List.foldl_append]
  rfl

theorem Stable.trace (h : Stable D F P s J t) (hw : Ready n D B s W) (hr : Realizes n D B F H)
    (k : ℕ) : H (stateAt W (compile W (batch B J)) k) ↔ P := by
  induction h generalizing W k with
  | nil hs =>
    simp [batch,stateAt]
    exact (hr.rest hw).trans hs
  | @cons s t u j J hd hl hp _ ih =>
    have h1 := (hw.single hd hl).2
    simp only [batch,List.flatMap_cons,compile_append]
    by_cases hk : k ≤ (compile W (call B j)).length
    · rw [at_left hk]
      exact (hr.visit j hw hd hl.legal k).trans (hp _)
    · rw [at_right (Nat.le_of_not_ge hk)]
      exact ih h1 _

def Changes (H : Wiring → Prop) (W C : Wiring) (k : ℕ) :=
  ¬ (H (stateAt W C k) ↔ H (stateAt W C (k+1)))

theorem change_left (hk : k < A.length) : Changes H W (A ++ C) k ↔ Changes H W A k := by
  rw [Changes,at_left hk.le,at_left hk]
  rfl

theorem change_right (hk : A.length ≤ k) :
    Changes H W (A ++ C) k ↔ Changes H (A.foldl step W) C (k-A.length) := by
  rw [Changes,at_right hk,at_right (Nat.le_trans hk (Nat.le_succ _)),
    show k+1-A.length = k-A.length+1 by omega]
  rfl

theorem change_bound (h : Changes H W C k) : k < C.length := by
  by_contra! hn
  exact h (by simp [stateAt,List.take_of_length_le hn,List.take_of_length_le
    (Nat.le_trans hn (Nat.le_succ k))])

theorem Stable.flat (h : Stable D F P s J t) (hw : Ready n D B s W)
    (hr : Realizes n D B F H) (k : ℕ) : ¬ Changes H W (compile W (batch B J)) k :=
  fun hn => hn ((h.trace hw hr k).trans (h.trace hw hr _).symm)

theorem Realizes.single (hr : Realizes n D B F H) (hw : Ready n D B s W)
    {c : Wire} (hd : D i) (hl : Local s (i,[c]) t) (he : Sound D T F) (k : ℕ) :
    Changes H W (compile W (call B (i,[c]))) k ↔
      k = 2 ∧ ¬ (Accepts D F s ↔ Accepts D F t) := by
  have hread (l : ℕ) : H (stateAt W (compile W (call B (i,[c]))) l) ↔
      if l ≤ 2 then Accepts D F s else Accepts D F t := by
    rw [hr.visit _ hw hd hl.legal]
    by_cases hh : l ≤ 2
    · simp [hh,stateAt,Nat.sub_eq_zero_of_le hh]
    · have ha : Sparse (s i) := (hw.region i hd).sparse
      have hb : legal (s i) c = true := (Bool.and_eq_true _ _).mp hl.legal |>.1
      have hc := he.equiv i hd _ _ (ha.next hb) hl.sparse hl.result
      have ht : 1 ≤ l-2 := by omega
      rw [ite_eq_right hh]
      simp only [stateAt,List.take_of_length_le (show [c].length ≤ l-2 from ht),
        List.foldl_cons,List.foldl_nil]
      apply forall_congr'; intro j; apply forall_congr'; intro hj
      by_cases hj' : j = i
      · subst j
        simpa using hc
      · rw [update_of_ne hj',hl.other j hj']
  rw [Changes,hread,hread]
  split_ifs <;> simp_all <;> omega

def changed (F : Judge) (T : Table) (q : Event) :=
  ¬ (listPass F T (old q) ↔ listPass F T (new q))

theorem Realizes.center (hr : Realizes n D B F H) (hs : Sound D T F) (hc : Coherent D T q)
    (he : Correct F T q) (hw : Ready n D B (middle T q (rev q)) W) (k : ℕ) :
    Changes H W (compile W (call B (main q,[distinguished T q]))) k ↔
      k = 2 ∧ changed F T q := by
  have hv := hc.cross
  cases hv with
  | cons hd hl ht =>
    cases ht
    rw [hr.single hw hd hl hs,hs.middle hc,hs.middle hc,changed,he.before,he.after]

theorem Realizes.event (hr : Realizes n D B F H) (hs : Sound D T F) (hc : Coherent D T q)
    (he : Correct F T q) (hw : Ready n D B (holds T (old q)) W) (k : ℕ) :
    Changes H W (compile W (batch B (Schedule.event T q))) k ↔
      k = (batch B (prefixJobs T q)).length+2 ∧ changed F T q := by
  let pre := prefixJobs T q
  let mainJob := (main q,[distinguished T q])
  let A := compile W (batch B pre)
  let U := A.foldl step W
  let C := compile U (call B mainJob)
  let V := C.foldl step U
  let S := compile V (batch B (suffixJobs T q))
  have hx : compile W (batch B (Schedule.event T q)) = A ++ C ++ S := by
    simp only [Schedule.event,batch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,compile_append,List.foldl_append]
    rfl
  have hu : Ready n D B (middle T q (rev q)) U := (hc.start.run hw).2
  have hv : Ready n D B (middle T q (!rev q)) V := by
    simpa only [batch,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using (hc.cross.run hu).2
  have ha : A.length = (batch B (prefixJobs T q)).length := compile_length _ _
  have hal : 5 = C.length := by simp [C,call,mainJob]
  rw [hx,List.append_assoc]
  by_cases h1 : k < A.length
  · rw [change_left h1]
    have hnot : ¬ Changes H W A k := (hs.prepare hc he).flat hw hr _
    simp [hnot,show k ≠ (batch B (prefixJobs T q)).length+2 by omega]
  rw [change_right (Nat.le_of_not_lt h1)]
  by_cases h2 : k-A.length < C.length
  · rw [change_left h2]
    exact (hr.center hs hc he hu _).trans (and_congr (by omega) Iff.rfl)
  · rw [change_right (Nat.le_of_not_lt h2)]
    have hnot : ¬ Changes H V S (k-A.length-C.length) := (hs.cleanup hc he).flat hv hr _
    exact iff_of_false hnot (by rintro ⟨hk,_⟩; omega)

variable {Q : List Event} {M : Keys}

def atMarker (B : Address) (T : Table) (F : Judge) (Q : List Event) (k : ℕ) :=
  ∃ P q R, Q = P ++ q :: R ∧ 2*k+1 = marker B (beforeJobs T P q) ∧ changed F T q

theorem batch_append (B : Address) (J K : Jobs) :
    batch B (J ++ K) = batch B J ++ batch B K := List.flatMap_append

theorem event_length (B : Address) (T : Table) (q : Event) :
    (batch B (event T q)).length = (batch B (prefixJobs T q)).length+5+
      (batch B (suffixJobs T q)).length := by
  rw [event,batch_append,batch_append,List.length_append,List.length_append]
  simp [batch,call]

theorem marker_split (B : Address) (T : Table) (q : Event) (Q : List Event) (k : ℕ) :
    atMarker B T F (q :: Q) k ↔
      (k = (batch B (prefixJobs T q)).length+2 ∧ changed F T q) ∨
      ((batch B (event T q)).length ≤ k ∧
        atMarker B T F Q (k - (batch B (event T q)).length)) := by
  constructor
  · rintro ⟨P,e,R,he,hm,hc⟩
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      simp only [marker,beforeJobs,programJobs,List.flatMap_nil,List.nil_append] at hm
      exact .inl ⟨by omega,hc⟩
    | cons e' P =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      change 2*k+1 = marker B ((event T q ++ programJobs T P) ++ prefixJobs T e) at hm
      rw [List.append_assoc,marker,batch_append,List.length_append] at hm
      exact .inr ⟨by omega,P,e,R,rfl,by unfold marker beforeJobs; omega,hc⟩
  · rintro (⟨hk,hc⟩|⟨hk,P,e,R,hq,hm,hc⟩)
    · refine ⟨[],q,Q,rfl,?_,hc⟩
      simp only [marker,beforeJobs,programJobs,List.flatMap_nil,List.nil_append]
      omega
    · refine ⟨q :: P,e,R,by simp [hq],?_,hc⟩
      change 2*k+1 = marker B ((event T q ++ programJobs T P) ++ prefixJobs T e)
      rw [List.append_assoc,marker,batch_append,List.length_append]
      unfold marker beforeJobs at hm
      omega

theorem Realizes.exact (hr : Realizes n D B F H) (hs : Sound D T F)
    (hc : Sequence D T L Q M) (he : ∀ q ∈ Q, Correct F T q)
    (hw : Ready n D B (holds T L) W) (k : ℕ) :
    Changes H W (compile W (batch B (programJobs T Q))) k ↔ atMarker B T F Q k := by
  induction hc generalizing W k with
  | nil =>
    simp [atMarker,Changes,programJobs,batch,stateAt]
  | @cons q Q M hg _ ih =>
    let A := compile W (batch B (Schedule.event T q))
    let U := A.foldl step W
    have hu : Ready n D B (holds T (new q)) U := (hg.valid.run hw).2
    have ha : A.length = (batch B (Schedule.event T q)).length := compile_length _ _
    rw [marker_split]
    change Changes H W (compile W (batch B (Schedule.event T q ++ programJobs T Q))) k ↔ _
    rw [batch_append,compile_append]
    by_cases hk : k < A.length
    · rw [change_left hk,hr.event hs hg (he q List.mem_cons_self) hw]
      simp [show ¬ (batch B (Schedule.event T q)).length ≤ k by omega]
    · rw [change_right (Nat.le_of_not_lt hk)]
      have hx := ih (fun e hm => he e (List.mem_cons_of_mem _ hm)) hu (k-A.length)
      have hb := event_length B T q
      simpa only [show k ≠ (batch B (prefixJobs T q)).length+2 by omega,false_and,false_or,
        show (batch B (Schedule.event T q)).length ≤ k by omega,true_and,A,compile_length] using hx

theorem Plan.exact (p : Plan n W D T B Q) (hr : Realizes n D B F H) (hs : Sound D T F)
    (he : ∀ q ∈ Q, Correct F T q) (k : ℕ) :
    ¬ (H (p.root.row k) ↔ H (p.root.row (k+1))) ↔ atMarker B T F Q k := by
  rw [root,p.closes.row,p.closes.row]
  exact hr.exact hs p.coherent he p.start k

end SmithOdd.Pairing.Schedule
