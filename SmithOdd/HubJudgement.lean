module
public import SmithOdd.HubEventsPoly

/-! The protection argument for an arbitrary fixed setting of the data
bits. The old predicate protects preparation. The guard and main state
jointly protect retirement of the old predicate. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Function Network

abbrev Judge := ℕ → Wiring → Prop

def Accepts (D : ℕ → Prop) (F : Judge) (s : Bank) := ∀ i, D i → F i (s i)
def listPass (F : Judge) (T : Table) (L : Keys) :=
  ∀ i ∈ L, F i (side (T i) true)

structure Sound (D : ℕ → Prop) (T : Table) (F : Judge) : Prop where
  equiv : ∀ i, D i → ∀ U V, Sparse U → Sparse V → SameMates U V → (F i U ↔ F i V)
  rest : ∀ i, D i → F i (base (T i))
  preserve : ∀ i, D i → ∀ b, F i (side (T i) b) →
    ∀ k, F i (stateAt (base (T i)) (route (T i) b) k)

def Protected (D : ℕ → Prop) (F : Judge) (P : Prop) (s : Bank) (j : Job) :=
  ∀ k, Accepts D F (update s j.1 (stateAt (s j.1) j.2 k)) ↔ P

inductive Stable (D : ℕ → Prop) (F : Judge) (P : Prop) : Bank → Jobs → Bank → Prop
  | nil {s : Bank} (hs : Accepts D F s ↔ P) : Stable D F P s [] s
  | cons {s t u : Bank} {j : Job} {J : Jobs} (hd : D j.1) (hl : Local s j t)
      (hp : Protected D F P s j) (hr : Stable D F P t J u) : Stable D F P s (j :: J) u

variable {D : ℕ → Prop} {F : Judge} {T : Table} {P : Prop} {L : Keys}
    {s t u : Bank} {i : ℕ} {J K : Jobs} {q : Event}

theorem Stable.append (h : Stable D F P s J t) (g : Stable D F P t K u) :
    Stable D F P s (J ++ K) u := by
  induction h with
  | nil => exact g
  | cons hd hl hp _ ih => exact .cons hd hl hp (ih g)

theorem Stable.valid (h : Stable D F P s J t) : Valid D s J t := by
  induction h with
  | nil => exact .nil _
  | cons hd hl _ _ ih => exact .cons hd hl ih

theorem Stable.first (h : Stable D F P s J t) : Accepts D F s ↔ P := by
  cases h with
  | nil hs => exact hs
  | cons _ _ hp _ => simpa [stateAt] using hp 0

theorem Stable.last (h : Stable D F P s J t) : Accepts D F t ↔ P := by
  induction h with
  | nil hs => exact hs
  | cons _ _ _ _ ih => exact ih

theorem accept_update {V : Wiring} (hd : D i) (hs : F i (s i)) :
    Accepts D F (update s i V) ↔ Accepts D F s ∧ F i V := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa using h i hd⟩
    by_cases he : j = i
    · exact he ▸ hs
    · simpa [he] using h j hj
  · rintro ⟨h,hv⟩ j hj
    by_cases he : j = i
    · simpa [he]
    · simpa [he] using h j hj

theorem Sound.holds (h : Sound D T F) (hp : Prepared D T L) :
    Accepts D F (Schedule.holds T L) ↔ listPass F T L := by
  constructor
  · intro g i hi
    simpa [Schedule.holds,overlay,hi] using g i (hp.domain i hi)
  · intro g i hi
    by_cases hm : i ∈ L
    · simpa [Schedule.holds,overlay,hm] using g i hm
    · simpa [Schedule.holds,overlay,hm,Schedule.rest] using h.rest i hi

theorem Sound.backwards (h : Sound D T F) (hd : D i) (hg : Good (T i))
    (b : Bool) (hp : F i (side (T i) b)) (k : ℕ) :
    F i (stateAt (side (T i) b) (retreat (T i) b) k) := by
  let W := base (T i)
  let C := route (T i) b
  let A := C.take (C.length-k)
  let B := C.drop (C.length-k)
  have he : C = A ++ B := (List.take_append_drop _ _).symm
  have hl : legalWord W C = true := hg.paths b
  rw [he,legal_append,Bool.and_eq_true] at hl
  have hw : Sparse W := hg.start
  have ha := (hw.run hl.1).1
  obtain ⟨hb,hm⟩ := ha.back hl.2
  have hk : (inverse (A.foldl step W) B).length = min k C.length := by
    rw [inverse_length]
    simp only [B,List.length_drop]
    omega
  have hx : (inverse W C).take k = inverse (A.foldl step W) B := by
    rw [he,inverse_append]
    by_cases hk' : k ≤ C.length
    · have hh : k = (inverse (A.foldl step W) B).length := by omega
      rw [hh,List.take_left]
    · have h0 : A = [] := by simp [A,Nat.sub_eq_zero_of_le (by omega : C.length ≤ k)]
      have hlen : B.length ≤ k := by simp only [B,List.length_drop]; omega
      rw [h0,inverse,List.append_nil,List.take_of_length_le (by rw [inverse_length]; exact hlen)]
  have hy := ((ha.run hl.2).1.run hb).1
  change F i (((inverse W C).take k).foldl step (C.foldl step W))
  rw [hx]
  conv => arg 2; arg 2; rw [he,List.foldl_append]
  exact (h.equiv i hd _ _ hy ha hm).mpr (h.preserve i hd b hp _)

theorem Sound.forward (h : Sound D T F) (hd : D i) (hg : Good (T i)) (b : Bool)
    (hs : s i = base (T i)) (hp : Accepts D F s ↔ P) (ht : P → F i (side (T i) b)) :
    Stable D F P s [(i,route (T i) b)] (update s i (side (T i) b)) := by
  have hi : F i (s i) := hs.symm ▸ h.rest i hd
  have hv : Valid D s [(i,route (T i) b)] (update s i (side (T i) b)) :=
    Valid.enter hd hg b hs
  cases hv with
  | cons _ hl hr =>
    cases hr
    refine .cons hd hl ?_ (.nil ?_)
    · intro k
      simp only [hs,accept_update hd hi,hp]
      exact and_iff_left_of_imp (fun hP => h.preserve i hd b (ht hP) k)
    · rw [accept_update hd hi,hp]
      exact and_iff_left_of_imp ht

theorem Sound.backward (h : Sound D T F) (hd : D i) (hg : Good (T i)) (b : Bool)
    (hs : s i = base (T i)) (hp : Accepts D F s ↔ P) (ht : P → F i (side (T i) b)) :
    Stable D F P (update s i (side (T i) b)) [(i,retreat (T i) b)] s := by
  have hi : F i (s i) := hs.symm ▸ h.rest i hd
  have hv : Valid D (update s i (side (T i) b)) [(i,retreat (T i) b)] s := by
    have h5 := Valid.leave (s := update s i (side (T i) b)) hd hg b (by simp)
    simpa [← hs] using h5
  cases hv with
  | cons _ hl hr =>
    cases hr
    refine .cons hd hl ?_ (.nil hp)
    intro k
    simp only [update_self,update_idem,accept_update hd hi,hp]
    exact and_iff_left_of_imp (fun hP => h.backwards hd hg b (ht hP) k)

theorem Sound.flip (h : Sound D T F) (hL : Prepared D T L)
    (hs : ∀ i ∈ L, s i = base (T i)) (hp : Accepts D F s ↔ P) (ht : P → listPass F T L) :
    Stable D F P s (enable T L) (overlay T L s) ∧
    Stable D F P (overlay T L s) (disable T L) s := by
  induction L generalizing s with
  | nil =>
    have h0 : overlay T [] s = s := by funext i; simp [overlay]
    rw [h0]
    exact ⟨.nil hp,.nil hp⟩
  | cons i L ih =>
    let u := update s i (side (T i) true)
    have hi := (List.nodup_cons.mp hL.nodup).1
    have hd := hL.domain i List.mem_cons_self
    have hg := hL.good i List.mem_cons_self
    have hh := hs i List.mem_cons_self
    have he : overlay T (i :: L) s = overlay T L u := by
      funext j
      by_cases hj : j = i
      · simp [overlay,u,hj,hi]
      · simp [overlay,u,hj]
    have hu (j : ℕ) (hj : j ∈ L) : u j = base (T j) := by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp [u,hji,hs j (List.mem_cons_of_mem _ hj)]
    have h3 : Stable D F P s [(i,right (T i))] u :=
      h.forward hd hg true hh hp (fun hP => ht hP i List.mem_cons_self)
    have h4 := h.backward hd hg true hh hp (fun hP => ht hP i List.mem_cons_self)
    obtain ⟨h1,h2⟩ := ih hL.tail hu h3.last (fun hP j hj => ht hP j (List.mem_cons_of_mem _ hj))
    rw [he]
    refine ⟨h3.append h1,?_⟩
    simpa [disable] using h2.append h4

def predicate (F : Judge) (T : Table) (q : Event) (b : Bool) :=
  listPass F T (guards q) ∧ F (main q) (side (T (main q)) b)

structure Correct (F : Judge) (T : Table) (q : Event) : Prop where
  before : listPass F T (old q) ↔ predicate F T q (rev q)
  after : listPass F T (new q) ↔ predicate F T q (!rev q)

theorem Sound.middle (h : Sound D T F) (hc : Coherent D T q) (b : Bool) :
    Accepts D F (Schedule.middle T q b) ↔ predicate F T q b := by
  have hs : F (main q) (Schedule.holds T (guards q) (main q)) := by
    simpa [Schedule.holds,overlay,Schedule.rest,hc.outside] using h.rest _ hc.atMain
  rw [Schedule.middle,accept_update hc.atMain hs,h.holds hc.tests,predicate]

theorem Sound.prepare (h : Sound D T F) (hc : Coherent D T q) (he : Correct F T q) :
    Stable D F (listPass F T (old q)) (Schedule.holds T (old q))
      (prefixJobs T q) (Schedule.middle T q (rev q)) := by
  have h1 := (h.flip hc.tests (s := Schedule.holds T (old q))
    (fun i hi => by simp [Schedule.holds,overlay,Schedule.rest,(hc.fresh i hi).1])
    (h.holds hc.before) (fun hp => (he.before.mp hp).1)).1
  have h2 := h.forward (s := overlay T (guards q) (Schedule.holds T (old q))) hc.atMain hc.routes
    (rev q) (by simp [Schedule.holds,overlay,Schedule.rest,hc.outside,hc.left])
    h1.last (fun hp => (he.before.mp hp).2)
  have h3 := (h.flip hc.before (s := Schedule.middle T q (rev q)) (fun i hi => by
    have hm : i ≠ main q := fun h' => hc.left (h' ▸ hi)
    have hg : i ∉ guards q := fun h' => (hc.fresh i h').1 hi
    simp [Schedule.middle,hm,Schedule.holds,overlay,hg,Schedule.rest])
    ((h.middle hc _).trans he.before.symm) id).2
  have hu : update (overlay T (guards q) (Schedule.holds T (old q))) (main q)
      (side (T (main q)) (rev q)) = overlay T (old q) (Schedule.middle T q (rev q)) := by
    funext i
    by_cases hm : i = main q
    · simp [Schedule.middle,overlay,hm,hc.left]
    · simp only [Schedule.middle,update_of_ne hm,Schedule.holds,overlay]
      split_ifs <;> rfl
  rw [hu] at h2
  exact (h1.append h2).append h3

theorem Sound.cleanup (h : Sound D T F) (hc : Coherent D T q) (he : Correct F T q) :
    Stable D F (listPass F T (new q)) (Schedule.middle T q (!rev q))
      (suffixJobs T q) (Schedule.holds T (new q)) := by
  have h1 := (h.flip hc.after (s := Schedule.middle T q (!rev q)) (fun i hi => by
    have hm : i ≠ main q := fun h' => hc.right (h' ▸ hi)
    have hg : i ∉ guards q := fun h' => (hc.fresh i h').2 hi
    simp [Schedule.middle,hm,Schedule.holds,overlay,hg,Schedule.rest])
    ((h.middle hc _).trans he.after.symm) id).1
  have h3 := (h.flip hc.tests (s := Schedule.holds T (new q))
    (fun i hi => by simp [Schedule.holds,overlay,Schedule.rest,(hc.fresh i hi).2])
    (h.holds hc.after) (fun hp => (he.after.mp hp).1)).2
  have h2 := h.backward (s := overlay T (guards q) (Schedule.holds T (new q))) hc.atMain hc.routes
    (!rev q) (by simp [overlay,hc.outside,Schedule.holds,hc.right,Schedule.rest])
    h3.first (fun hp => (he.after.mp hp).2)
  have hu : update (overlay T (guards q) (Schedule.holds T (new q))) (main q)
      (side (T (main q)) (!rev q)) = overlay T (new q) (Schedule.middle T q (!rev q)) := by
    funext i
    by_cases hm : i = main q
    · simp [Schedule.middle,overlay,hm,hc.right]
    · simp only [Schedule.middle,update_of_ne hm,Schedule.holds,overlay]
      split_ifs <;> rfl
  rw [hu] at h2
  exact (h1.append h2).append h3

end SmithOdd.Pairing.Schedule
