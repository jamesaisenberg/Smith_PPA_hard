module
public import SmithOdd.HubEvents

/-! Legality of an event sequence. At each boundary the old predicate
is enabled. The main block switches while exactly its guard is enabled.
Every other block is restored by the end of the event. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Function

variable {D : ℕ → Prop} {T : Table} {s : Bank} {L : Keys} {q : Event}

def overlay (T : Table) (L : Keys) (s : Bank) : Bank :=
  fun i => if i ∈ L then side (T i) true else s i

def rest (T : Table) : Bank := fun i => base (T i)
def holds (T : Table) (L : Keys) := overlay T L (rest T)
def middle (T : Table) (q : Event) (b : Bool) :=
  update (holds T (guards q)) (main q) (side (T (main q)) b)

structure Prepared (D : ℕ → Prop) (T : Table) (L : Keys) : Prop where
  nodup : L.Nodup
  domain : ∀ i ∈ L, D i
  good : ∀ i ∈ L, Good (T i)

theorem Prepared.tail {i : ℕ} (h : Prepared D T (i :: L)) : Prepared D T L :=
  ⟨(List.nodup_cons.mp h.nodup).2,fun j hj => h.domain j (List.mem_cons_of_mem _ hj),
    fun j hj => h.good j (List.mem_cons_of_mem _ hj)⟩

theorem Prepared.flip (h : Prepared D T L) (hs : ∀ i ∈ L, s i = base (T i)) :
    Valid D s (enable T L) (overlay T L s) ∧
    Valid D (overlay T L s) (disable T L) s := by
  induction L generalizing s with
  | nil =>
    have h0 : overlay T [] s = s := by funext i; simp [overlay]
    rw [h0]
    exact ⟨.nil _,.nil _⟩
  | cons i L ih =>
    let u := update s i (side (T i) true)
    have hi := (List.nodup_cons.mp h.nodup).1
    have hd := h.domain i List.mem_cons_self
    have hg := h.good i List.mem_cons_self
    have hh := hs i List.mem_cons_self
    have he : overlay T (i :: L) s = overlay T L u := by
      funext j
      by_cases hj : j = i
      · simp [overlay,u,hj,hi]
      · simp [overlay,u,hj]
    have hu (j : ℕ) (hj : j ∈ L) : u j = base (T j) := by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp [u,hji,hs j (List.mem_cons_of_mem _ hj)]
    obtain ⟨h1,h2⟩ := ih h.tail hu
    have h3 : Valid D s [(i,right (T i))] u := Valid.enter hd hg true hh
    have h4 : Valid D u [(i,retreat (T i) true)] s := by
      have h5 := Valid.leave (s := u) hd hg true (by simp [u])
      simpa [u,← hh] using h5
    rw [he]
    refine ⟨h3.append h1,?_⟩
    simpa [disable] using h2.append h4

structure Coherent (D : ℕ → Prop) (T : Table) (q : Event) : Prop where
  atMain : D (main q)
  routes : Good (T (main q))
  tests : Prepared D T (guards q)
  before : Prepared D T (old q)
  after : Prepared D T (new q)
  outside : main q ∉ guards q
  left : main q ∉ old q
  right : main q ∉ new q
  fresh : ∀ i ∈ guards q, i ∉ old q ∧ i ∉ new q

theorem Coherent.start (h : Coherent D T q) :
    Valid D (holds T (old q)) (prefixJobs T q) (middle T q (rev q)) := by
  have h1 := (h.tests.flip (s := holds T (old q))
    (fun i hi => by simp [holds,overlay,rest,(h.fresh i hi).1])).1
  have h2 := Valid.enter (s := overlay T (guards q) (holds T (old q))) h.atMain h.routes
    (rev q) (by simp [holds,overlay,rest,h.outside,h.left])
  have h3 := (h.before.flip (s := middle T q (rev q)) (fun i hi => by
    have hm : i ≠ main q := fun h' => h.left (h' ▸ hi)
    have hg : i ∉ guards q := fun h' => (h.fresh i h').1 hi
    simp [middle,hm,holds,overlay,hg,rest])).2
  have he : update (overlay T (guards q) (holds T (old q))) (main q)
      (side (T (main q)) (rev q)) = overlay T (old q) (middle T q (rev q)) := by
    funext i
    by_cases hm : i = main q
    · simp [middle,overlay,hm,h.left]
    · simp only [middle,update_of_ne hm,holds,overlay]
      split_ifs <;> rfl
  rw [he] at h2
  exact (h1.append h2).append h3

theorem Coherent.cross (h : Coherent D T q) :
    Valid D (middle T q (rev q)) [(main q,[distinguished T q])] (middle T q (!rev q)) := by
  have ht := Valid.cross (s := middle T q (rev q)) h.atMain h.routes (rev q)
    (by simp [middle])
  simpa [distinguished,middle] using ht

theorem Coherent.finish (h : Coherent D T q) :
    Valid D (middle T q (!rev q)) (suffixJobs T q) (holds T (new q)) := by
  have h1 := (h.after.flip (s := middle T q (!rev q)) (fun i hi => by
    have hm : i ≠ main q := fun h' => h.right (h' ▸ hi)
    have hg : i ∉ guards q := fun h' => (h.fresh i h').2 hi
    simp [middle,hm,holds,overlay,hg,rest])).1
  have h2 := Valid.leave (s := overlay T (new q) (middle T q (!rev q))) h.atMain h.routes
    (!rev q) (by simp [middle,overlay,h.right])
  have h3 := (h.tests.flip (s := holds T (new q))
    (fun i hi => by simp [holds,overlay,rest,(h.fresh i hi).2])).2
  have he : update (overlay T (new q) (middle T q (!rev q))) (main q)
      (base (T (main q))) = overlay T (guards q) (holds T (new q)) := by
    funext i
    by_cases hm : i = main q
    · simp [middle,overlay,hm,h.right,h.outside,holds,rest]
    · simp only [middle,update_of_ne hm,holds,overlay]
      split_ifs <;> rfl
  rw [he] at h2
  exact (h1.append h2).append h3

theorem Coherent.valid (h : Coherent D T q) :
    Valid D (holds T (old q)) (event T q) (holds T (new q)) :=
  (h.start.append h.cross).append h.finish

inductive Sequence (D : ℕ → Prop) (T : Table) : Keys → List Event → Keys → Prop
  | nil (L : Keys) : Sequence D T L [] L
  | cons {q : Event} {Q : List Event} {M : Keys} (h : Coherent D T q)
      (tail : Sequence D T (new q) Q M) : Sequence D T (old q) (q :: Q) M

variable {Q : List Event} {M : Keys}

theorem Sequence.valid (h : Sequence D T L Q M) :
    Valid D (holds T L) (programJobs T Q) (holds T M) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact h.valid.append ih

theorem Sequence.split {P : List Event} (h : Sequence D T L (P ++ q :: Q) M) :
    Sequence D T L P (old q) ∧ Coherent D T q ∧ Sequence D T (new q) Q M := by
  induction P generalizing L with
  | nil =>
    cases h with
    | cons hg ht => exact ⟨.nil _,hg,ht⟩
  | cons a P ih =>
    cases h with
    | cons hg ht =>
      obtain ⟨h1,h2,h3⟩ := ih ht
      exact ⟨.cons hg h1,h2,h3⟩

variable {n : ℕ} {W : Wiring} {B : Address} {P : List Event}

theorem Sequence.before (h : Sequence D T L (P ++ q :: Q) M) :
    Valid D (holds T L) (beforeJobs T P q) (middle T q (rev q)) :=
  h.split.1.valid.append h.split.2.1.start

theorem Sequence.after (h : Sequence D T L (P ++ q :: Q) M) :
    Valid D (middle T q (!rev q)) (afterJobs T q Q) (holds T M) :=
  h.split.2.1.finish.append h.split.2.2.valid

structure Plan (n : ℕ) (W : Wiring) (D : ℕ → Prop) (T : Table) (B : Address)
    (Q : List Event) where
  initial : Ready n D B (rest T) W
  first : Keys
  last : Keys
  prepared : Prepared D T first
  coherent : Sequence D T first Q last
  nonempty : Q ≠ []

def warm (W : Wiring) (B : Address) (T : Table) (L : Keys) :=
  (compile W (batch B (enable T L))).foldl step W

def code (W : Wiring) (B : Address) (T : Table) (L : Keys) (Q : List Event) :=
  compile (warm W B T L) (batch B (programJobs T Q))

namespace Plan

variable (p : Plan n W D T B Q)

theorem start : Ready n D B (holds T p.first) (warm W B T p.first) :=
  (((p.prepared.flip (s := rest T) (fun _ _ => rfl)).1).run p.initial).2

theorem closes : Closing n (warm W B T p.first) (code W B T p.first Q) :=
  p.coherent.valid.closing p.start (programJobs_ne T p.nonempty)

def root := p.closes.word

theorem boundary (p : Plan n W D T B (P ++ q :: Q)) :
    ∃ k < p.root.cmds.length, marker B (beforeJobs T P q) = 2*k+3 ∧
      target p.root.cmds k = (distinguished T q).1 ∧
      p.root.row ((batch B (beforeJobs T P q)).length+3) =
        step (p.root.row ((batch B (beforeJobs T P q)).length+2)) (distinguished T q) := by
  have hc := (p.coherent.before.append p.coherent.split.2.1.cross).append p.coherent.after
  obtain ⟨k,hk,he,ht,A,ha,hb⟩ := hc.marker_at p.start
  rw [← ha] at hb
  unfold root Closing.word code
  simp only [split_event]
  exact ⟨k,hk,he,ht,hb⟩

end Plan
end SmithOdd.Pairing.Schedule
