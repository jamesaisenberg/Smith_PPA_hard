module
public import SmithOdd.Command

/-!
Suppressing wire junctions. Duplicate each junction into two distinct
contacts and give it a bridge. The ordinary wires form a matching on the
free and duplicated contacts. Contracting a bridge either splices two
different wires, or finds a closed circuit with no free end.
-/
@[expose] public section
namespace SmithOdd.Pairing
open Network Function

variable {x y : ℕ} {W D : Wiring} {S : List ℕ}

/-- Invariant for reducing a list of bridges on a set S of free contacts. -/
structure Layout (S : List ℕ) (W D : Wiring) : Prop where
  distinct : (ends W).Nodup
  cover : (ends W).Perm (ends D ++ S)

def Within (S : List ℕ) (f : Color ℕ) (c : Bool) := ∀ i ∈ S, f i = c

/-- A successful reduction preserves all boundary colors and detects
any component that fails to meet the boundary. -/
structure Projects (S : List ℕ) (W R : Wiring) : Prop where
  cover : (ends R).Perm S
  restrict : ∀ f, Respects W f → Respects R f
  extend : ∀ f, Respects R f → ∃ g, Respects W g ∧ ∀ i ∈ S, g i = f i
  anchor : ∀ f c, Respects W f → Within S f c → Within (ends W) f c

def Detached (S : List ℕ) (W : Wiring) : Prop :=
  ∃ f, Respects W f ∧ Within S f false ∧ ∃ i ∈ ends W, f i = true

theorem endpoints {a b : ℕ} (he : (a,b) ∈ W ∨ (b,a) ∈ W) : a ∈ ends W ∧ b ∈ ends W := by
  rcases he with he|he <;> constructor <;> exact List.mem_flatMap.mpr ⟨_,he,by simp⟩

theorem partner_inv (hd : (ends W).Nodup) (h : x ∈ ends W) :
    partner (partner x W) W = x := partner_of_mem hd (Or.symm (partner_mem h))

theorem remove_partner (hd : (ends W).Nodup)
    (hy : y ∈ ends (removeAt x W)) : partner y W = partner y (removeAt x W) := by
  apply partner_of_mem hd
  rcases partner_mem hy with he|he
  · exact .inl (List.mem_filter.mp he).1
  · exact .inr (List.mem_filter.mp he).1

private theorem free_of_extract {T : List ℕ} (hd : (ends W).Nodup)
    (h : (ends W).Perm (x :: y :: T)) :
    x ∉ T ∧ y ∉ T ∧ x ≠ y ∧ x ∈ ends W ∧ y ∈ ends W := by
  have hh := h.nodup_iff.mp hd
  simp only [List.nodup_cons,List.mem_cons,not_or] at hh
  exact ⟨hh.1.2,hh.2.1,hh.1.1,h.mem_iff.mpr (by simp),h.mem_iff.mpr (by simp)⟩

private theorem avoids {R : Wiring} (h : x ∉ ends R) {f g : Color ℕ}
    (he : ∀ i, i ≠ x → f i = g i) : Respects R f ↔ Respects R g := by
  unfold Respects
  apply forall_congr'; intro e; apply forall_congr'; intro hm
  have h1 : e.1 ≠ x := fun eq => h (eq ▸ List.mem_flatMap.mpr ⟨_,hm,by simp⟩)
  have h2 : e.2 ≠ x := fun eq => h (eq ▸ List.mem_flatMap.mpr ⟨_,hm,by simp⟩)
  rw [he _ h1,he _ h2]

private theorem tail_mem {a b : ℕ} {T : List ℕ}
    (h : (ends W).Perm (x :: y :: T)) (h' : (ends W).Perm (x :: a :: y :: b :: ends D)) :
    (a :: b :: ends D).Perm T := by
  apply List.Perm.cons_inv (a := y)
  apply List.Perm.cons_inv (a := x)
  exact (.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (h'.symm.trans h))

private theorem avoid_two {R : Wiring} (h1 : x ∉ ends R) (h2 : y ∉ ends R) (f : Color ℕ)
    (c : Bool) : Respects R (Tape.tie x y f c) ↔ Respects R f := by
  exact (avoids (g := update f y c) h1 (fun i h => by simp [Tape.tie,h])).trans
    (avoids h2 (fun i h => by simp [h]))

private theorem splice_project {T : List ℕ} {a b : ℕ} {R : Wiring} (hd : (ends W).Nodup)
    (h : (ends W).Perm (x :: y :: T)) (h' : (ends W).Perm (x :: a :: y :: b :: ends R))
    (hr : ∀ f, Respects W f ↔ f x = f a ∧ f y = f b ∧ Respects R f) :
    Projects T (W ++ [(x,y)]) ((a,b) :: R) := by
  have hn := h'.nodup_iff.mp hd
  obtain ⟨hx,hy,hne,_,_⟩ := free_of_extract hd h
  have hc : (ends ((a,b)::R)).Perm T := tail_mem h h'
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have hx' : x ∉ ends R := by tauto
  have hy' : y ∉ ends R := by tauto
  refine ⟨hc,?_,?_,?_⟩
  · intro f hf
    simp only [respects_append,respects_cons,hr] at hf
    rw [respects_cons]; grind
  · intro f hf
    rw [respects_cons] at hf
    refine ⟨Tape.tie x y f (f a),?_,?_⟩
    · rw [respects_append,hr,respects_cons,avoid_two hx' hy']
      have ha : a ≠ x := by grind
      have hay : a ≠ y := by grind
      have hb : b ≠ x := by grind
      have hby : b ≠ y := by grind
      simp [Tape.tie,hne.symm,ha,hay,hb,hby,hf.1,hf.2,show ∀ g : Color ℕ, Respects [] g by
        simp [Respects]]
    · intro i hi
      have hix : i ≠ x := by grind
      have hiy : i ≠ y := by grind
      simp [Tape.tie,hix,hiy]
  · intro f c hf ht i hi
    rw [respects_append,hr,respects_cons] at hf
    have ha : f a = c := ht a (hc.mem_iff.mp (by simp [ends]))
    have hh : i ∈ x :: y :: T ∨ i ∈ [x,y] := by
      rw [show ends (W ++ [(x,y)]) = ends W ++ [x,y] from List.flatMap_append,
        List.mem_append,h.mem_iff] at hi
      exact hi
    unfold Within at ht
    simp only [List.mem_cons,List.not_mem_nil] at hh
    grind

theorem contract_spec {T : List ℕ} (hd : (ends W).Nodup) (h : (ends W).Perm (x :: y :: T)) :
    match contract W (x,y) with
    | none => Detached T (W ++ [(x,y)])
    | some R => Projects T (W ++ [(x,y)]) R := by
  obtain ⟨hx,hy,hne,hmx,hmy⟩ := free_of_extract hd h
  obtain ⟨hp,hr⟩ := extract hd hmy
  have hpy := hp.nodup_iff.mp hd
  have hd' := (List.nodup_cons.mp (List.nodup_cons.mp hpy).2).2
  have hys : partner y W ≠ y := fun e =>
    (List.nodup_cons.mp hpy).1 (by simp [e])
  have hxs : partner x W ≠ x := by
    have hh := (extract hd hmx).1.nodup_iff.mp hd
    exact fun e => (List.nodup_cons.mp hh).1 (by simp [e])
  unfold contract
  simp only [beq_iff_eq,Bool.or_eq_true,hxs,hys,or_false]
  by_cases he : partner x W = y
  · have he' : partner y W = x := he ▸ partner_inv hd hmx
    rw [ite_eq_left he]
    rw [he'] at hp hr
    have hc : (ends (removeAt y W)).Perm T := by
      apply List.Perm.cons_inv (a := x)
      apply List.Perm.cons_inv (a := y)
      exact (hp.symm.trans h).trans (List.Perm.swap _ _ _)
    have h1 : x ∉ ends (removeAt y W) := fun h => hx (hc.mem_iff.mp h)
    have h2 : y ∉ ends (removeAt y W) := fun h => hy (hc.mem_iff.mp h)
    let f : Color ℕ := Tape.tie x y (fun _ => false) true
    have hf : f x = true ∧ f y = true := by simp [f,Tape.tie,hne.symm]
    refine ⟨f,?_,?_,x,List.mem_flatMap.mpr ⟨(x,y),by simp,by simp⟩,hf.1⟩
    · rw [respects_append,hr,respects_cons]
      exact ⟨⟨hf.2.trans hf.1.symm,(avoid_two h1 h2 _ _).mpr (fun _ _ => rfl)⟩,
        hf.1.trans hf.2.symm,by simp [Respects]⟩
    · intro i hi
      have hix : i ≠ x := by grind
      have hiy : i ≠ y := by grind
      simp [f,Tape.tie,hix,hiy]
  · rw [ite_eq_right he]
    have hne' : x ≠ partner y W := fun hh => he (hh ▸ partner_inv hd hmy)
    have hm : x ∈ ends (removeAt y W) := by
      have ht := hp.mem_iff.mp hmx
      simpa [hne,hne'] using ht
    obtain ⟨hp',hr'⟩ := extract hd' hm
    rw [← remove_partner hd hm] at hp' hr'
    have htot : (ends W).Perm (x :: partner x W :: y :: partner y W ::
        ends (removeAt x (removeAt y W))) := by
      apply (hp.trans (.cons y (.cons _ hp'))).trans
      exact (List.perm_append_comm (l₁ := [y,partner y W]) (l₂ := [x,partner x W])).append_right _
    apply splice_project hd h htot
    intro f
    rw [hr,hr']
    tauto

variable {R Q : Wiring} {T : List ℕ}

private theorem respects_of_agree {f g : Color ℕ} (hf : Respects W f)
    (he : ∀ i ∈ ends W, g i = f i) : Respects W g := by
  intro e hm
  rw [he _ (List.mem_flatMap.mpr ⟨e,hm,by simp⟩),
    he _ (List.mem_flatMap.mpr ⟨e,hm,by simp⟩)]
  exact hf e hm

@[simp] theorem ends_append (W D : Wiring) : ends (W ++ D) = ends W ++ ends D :=
  List.flatMap_append

theorem Projects.trans (hp : Projects (ends D ++ S) W R) (hq : Projects S (R ++ D) Q) :
    Projects S (W ++ D) Q := by
  refine ⟨hq.cover,?_,?_,?_⟩
  · intro f hf
    rw [respects_append] at hf
    exact hq.restrict f (respects_append.mpr ⟨hp.restrict f hf.1,hf.2⟩)
  · intro f hf
    obtain ⟨g,hg,hgf⟩ := hq.extend f hf
    rw [respects_append] at hg
    obtain ⟨t,ht,htg⟩ := hp.extend g hg.1
    refine ⟨t,respects_append.mpr ⟨ht,respects_of_agree hg.2
      (fun i hi => htg i (List.mem_append_left _ hi))⟩,?_⟩
    exact fun i hi => (htg i (List.mem_append_right _ hi)).trans (hgf i hi)
  · intro f c hf hc i hi
    rw [respects_append] at hf
    have he := hq.anchor f c (respects_append.mpr ⟨hp.restrict f hf.1,hf.2⟩) hc
    have ht : Within (ends D ++ S) f c := fun j hj =>
      he j (by rw [ends_append]; exact List.mem_append_left _ (hp.cover.mem_iff.mpr hj))
    rw [ends_append,List.mem_append] at hi
    exact hi.elim (hp.anchor _ _ hf.1 ht i) fun h => ht _ (List.mem_append_left _ h)

theorem Projects.detached (hp : Projects (ends D ++ S) W R)
    (ht : ends D ++ S ⊆ ends W) (hd : Detached S (R ++ D)) : Detached S (W ++ D) := by
  obtain ⟨f,hf,hc,i,hi,he⟩ := hd
  rw [respects_append] at hf
  obtain ⟨g,hg,hgf⟩ := hp.extend f hf.1
  have hi' : i ∈ ends D ++ S := by
    rw [ends_append,List.mem_append] at hi
    exact hi.elim hp.cover.mem_iff.mp (List.mem_append_left _)
  refine ⟨g,respects_append.mpr ⟨hg,respects_of_agree hf.2
     (fun i hi => hgf i (List.mem_append_left _ hi))⟩,?_,i,
     by rw [ends_append]; exact List.mem_append_left _ (ht hi'),(hgf _ hi').trans he⟩
  exact fun j hj => (hgf j (List.mem_append_right _ hj)).trans (hc _ hj)

theorem Detached.append (h : Detached (ends D ++ S) W) : Detached S (W ++ D) := by
  obtain ⟨f,hf,hc,i,hi,he⟩ := h
  refine ⟨f,respects_append.mpr ⟨hf,?_⟩,fun j hj => hc _ (List.mem_append_right _ hj),
    i,by rw [ends_append]; exact List.mem_append_left _ hi,he⟩
  exact respects_of_agree (f := fun _ => false) (fun _ _ => rfl)
    (fun j hj => hc _ (List.mem_append_left _ hj))

/-- Sequential bridge contraction preserves the full boundary relation.
Failure exhibits an honest disconnected component. -/
theorem reduce_spec (h : Layout S W D) :
    match reduceWires W D with
    | none => Detached S (W ++ D)
    | some Q => Projects S (W ++ D) Q := by
  induction D generalizing W with
  | nil =>
    simp only [reduceWires,List.append_nil]
    refine ⟨h.cover,fun _ hf => hf,fun f hf => ⟨f,hf,fun _ _ => rfl⟩,?_⟩
    exact fun _ _ _ hc i hi => hc _ (h.cover.mem_iff.mp hi)
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have ht : (ends W).Perm (x :: y :: (ends D ++ S)) := h.cover
    have hp := contract_spec h.distinct ht
    rw [reduceWires,show W ++ (x,y)::D = (W ++ [(x,y)]) ++ D by simp]
    cases he : contract W (x,y) with
    | none =>
      rw [he] at hp
      exact Detached.append (D := D) hp
    | some R =>
      rw [he] at hp
      change Projects (ends D ++ S) (W ++ [(x,y)]) R at hp
      have hn := (List.nodup_cons.mp (List.nodup_cons.mp
        (ht.nodup_iff.mp h.distinct)).2).2
      have hi := ih (W := R) ⟨hp.cover.nodup_iff.mpr hn,hp.cover⟩
      simp only [Option.bind_some]
      cases hh : reduceWires R D with
      | none =>
        rw [hh] at hi
        apply hp.detached _ hi
        intro i hm
        rw [ends_append]
        exact List.mem_append_left _ (ht.mem_iff.mpr (by simp [hm]))
      | some Q =>
        rw [hh] at hi
        exact hp.trans hi

theorem Layout.success (h : Layout S W D) (hn : ¬ Detached S (W ++ D)) :
    ∃ R, reduceWires W D = some R ∧ Projects S (W ++ D) R ∧ (ends R).Nodup := by
  have hp := reduce_spec h
  cases he : reduceWires W D with
  | none => rw [he] at hp; exact (hn hp).elim
  | some R =>
    rw [he] at hp
    change Projects S (W ++ D) R at hp
    exact ⟨R,rfl,hp,hp.cover.nodup_iff.mpr
      (List.nodup_append.mp (h.cover.nodup_iff.mp h.distinct)).2.1⟩

end SmithOdd.Pairing
