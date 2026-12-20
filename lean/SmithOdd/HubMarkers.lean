module
public import SmithOdd.HubRead

/-! Marker positions in the compiled word, indexed by events in their
original order. Each marker is odd, interior, and occurs exactly once. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Function Network

variable {D : ℕ → Prop} {n i : ℕ} {W E : Wiring} {B : Address} {T : Table}
  {Q P R : List Event} {q : Event} {d : Bank}

def Supplies (n : ℕ) (D : ℕ → Prop) (d : Bank) (Z : Wiring) :=
  ∀ f : Color ℕ, Respects Z f ↔ f 1 = f 2 ∧ f (n-1) = f 0 ∧
    ∀ i, D i → Respects (d i) f

theorem accepts_iff {Z : Wiring} (h : Supplies n D d Z) :
    Passes n W Z ↔ acceptsLine n D d W := by
  unfold Supplies at h
  simp only [Passes,h,acceptsLine,and_imp]

theorem Plan.classify_passes (p : Plan n W D T B Q) (h : Line n D B d)
    (hs : Sound D T (judge B d)) (he : ∀ q ∈ Q, Correct (judge B d) T q)
    (hz : Supplies n D d E) (k : ℕ) :
    ¬ (Passes n (p.root.row k) E ↔ Passes n (p.root.row (k+1)) E) ↔
      atMarker B T (judge B d) Q k := by
  rw [accepts_iff hz,accepts_iff hz,p.classify h hs he]

def site (B : Address) (T : Table) (Q : List Event) (i : ℕ) :=
  marker B (beforeJobs T (Q.take i) (Q.getD i ([],[],0,false,[])))

theorem marks_site (B : Address) (T : Table) (Q : List Event) :
    marks B T Q = (List.range Q.length).map (site B T Q) := rfl

theorem site_at (B : Address) (T : Table) (P : List Event) (q : Event) (R : List Event) :
    site B T (P ++ q :: R) P.length = marker B (beforeJobs T P q) := by
  simp [site,List.getD_eq_getElem?_getD]

theorem site_cons (B : Address) (T : Table) (q : Event) (Q : List Event) (i : ℕ) :
    site B T (q :: Q) (i+1) = 2*(batch B (event T q)).length + site B T Q i := by
  simp only [site,beforeJobs,List.take_succ_cons,List.getD_cons_succ,
    show ∀ P : List Event, programJobs T (q :: P) = event T q ++ programJobs T P from fun _ => rfl,
    List.append_assoc,marker,batch_append,List.length_append]
  omega

theorem marks_cons (B : Address) (T : Table) (q : Event) (Q : List Event) :
    marks B T (q :: Q) = marker B (prefixJobs T q) ::
      (marks B T Q).map (fun k => 2*(batch B (event T q)).length+k) := by
  rw [marks_site,marks_site,List.length_cons,List.range_succ_eq_map,List.map_cons,
    List.map_map,List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => site_cons _ _ _ _ _

theorem marks_sorted (B : Address) (T : Table) (Q : List Event) :
    (marks B T Q).Pairwise (· < ·) := by
  induction Q with
  | nil => exact .nil
  | cons q Q ih =>
    rw [marks_cons,List.pairwise_cons,List.pairwise_map]
    refine ⟨?_,ih.imp (fun h => Nat.add_lt_add_left h _)⟩
    intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    have hx := event_length B T q
    unfold marker
    omega

theorem marks_nodup (B : Address) (T : Table) (Q : List Event) :
    (marks B T Q).Nodup := (marks_sorted B T Q).imp (fun h => ne_of_lt h)

theorem marks_mem : i ∈ marks B T Q ↔ ∃ P q R,
    Q = P ++ q :: R ∧ i = marker B (beforeJobs T P q) := by
  rw [marks_site,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hl := List.mem_range.mp hj
    refine ⟨Q.take j,Q[j],Q.drop (j+1),?_,?_⟩
    · rw [← List.drop_eq_getElem_cons hl,List.take_append_drop]
    · simp [site,List.getD_eq_getElem?_getD,hl]
  · rintro ⟨P,q,R,rfl,rfl⟩
    exact ⟨P.length,List.mem_range.mpr (by simp),site_at _ _ _ _ _⟩

theorem Plan.hidden (p : Plan n W D T B Q) (hi : i ∈ marks B T Q) :
    ∃ k < p.root.cmds.length, i = 2*k+3 := by
  obtain ⟨P,q,R,rfl,rfl⟩ := marks_mem.mp hi
  obtain ⟨k,hk,he,_⟩ := p.boundary
  exact ⟨k,hk,he⟩

theorem marks_unique (hP : Q = P ++ q :: R) {P' R' : List Event} {q' : Event}
    (hP' : Q = P' ++ q' :: R') (he : marker B (beforeJobs T P q) =
      marker B (beforeJobs T P' q')) : P = P' ∧ q = q' ∧ R = R' := by
  have h1 : site B T Q P.length = site B T Q P'.length := by
    rw [show site B T Q P.length = _ from hP.symm ▸ site_at B T P q R,
      show site B T Q P'.length = _ from hP'.symm ▸ site_at B T P' q' R',he]
  have hh := marks_nodup B T Q
  rw [marks_site,List.nodup_map_iff_inj_on List.nodup_range] at hh
  have hl : P.length = P'.length :=
    hh _ (List.mem_range.mpr (by rw [hP]; simp)) _ (List.mem_range.mpr (by rw [hP']; simp)) h1
  have htake : Q.take P.length = P := by rw [hP,List.take_left]
  have htake' : Q.take P.length = P' := by rw [hP',hl,List.take_left]
  have hp := htake.symm.trans htake'
  rw [← hp] at hP' ⊢
  exact ⟨rfl,List.cons.inj (List.append_cancel_left (hP.symm.trans hP'))⟩

end SmithOdd.Pairing.Schedule
