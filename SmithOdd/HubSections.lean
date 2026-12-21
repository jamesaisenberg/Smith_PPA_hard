module
public import SmithOdd.HubClosing

/-! A region includes its left exterior contact and the ports of its
local matching. Its right exterior contact is outside this region and can
serve as the left contact of a different region. -/
@[expose] public section

namespace SmithOdd.Pairing

open Network

theorem Sparse.mem_iff {i : ℕ} {U : Wiring} (hu : Sparse U) :
    i ∈ ends U ↔ partner i U ≠ i :=
  ⟨hu.ne,fun h => by_contra fun hm => h (absent hm).2⟩

theorem SameMates.ends_perm {U V : Wiring} (h : SameMates U V) (hu : Sparse U)
    (hv : Sparse V) : (ends U).Perm (ends V) := by
  apply (List.perm_ext_iff_of_nodup hu.nodup hv.nodup).mpr
  intro i
  rw [hu.mem_iff,h i,hv.mem_iff]

namespace Schedule

variable {n a e : ℕ} {W U V : Wiring}

def touches (a : ℕ) (U : Wiring) (i : ℕ) := i = a ∨ i ≠ 0 ∧ i ∈ ends U

structure Region (n a e : ℕ) (U : Wiring) : Prop where
  sparse : Sparse U
  start : 1 < a
  stop : 1 < e
  bound : e < n
  distinct : a ≠ e
  spacer : 1 ∉ ends U
  left : a ∉ ends U
  right : e ∉ ends U
  span : ∀ x, x ∈ ends U ↔ x = 0 ∨ a < x ∧ x < e

theorem Region.move (h : Region n a e U) (hv : Sparse V) (he : (ends U).Perm (ends V)) :
    Region n a e V :=
  ⟨hv,h.start,h.stop,h.bound,h.distinct,fun hm => h.spacer (he.mem_iff.mpr hm),
    fun hm => h.left (he.mem_iff.mpr hm),fun hm => h.right (he.mem_iff.mpr hm),
    fun x => he.mem_iff.symm.trans (h.span x)⟩

theorem Stores.closed (hs : Stores W a U) (hu : Sparse U)
    {i : ℕ} (hi : touches a U i) : touches a U (partner i W) := by
  rcases hi with h|⟨hne,hm⟩
  · rw [h,hs.start hu]
    exact .inr ⟨hu.ne hu.zero,(endpoints (partner_mem hu.zero)).2⟩
  · have h := hs i hm
    rw [localName,ite_eq_right hne] at h
    rw [h]
    by_cases hp : partner i U = 0
    · exact .inl (by simp [localName,hp])
    · simp only [localName,hp,ite_false]
      exact .inr ⟨hp,(endpoints (partner_mem hm)).2⟩

theorem Region.separate (h : Region n a e U) (hw : Matches n W)
    (hp : partner 0 W = 1) (hs : Stores W a U) : Separated a e (partner e W) U := by
  have he := hw.mem.mpr h.bound
  have h0 := hw.mem.mpr (Nat.zero_lt_of_lt h.bound)
  have hw' : Sparse W := ⟨hw.nodup,h0⟩
  have hback := partner_inv hw.nodup he
  have hne := hw'.ne he
  have hge := h.stop
  have hga := h.start
  have h1 : partner 1 W = 0 := mate_back hw (by decide) hp
  have hno : ¬ touches a U (partner e W) := by
    intro hi
    have hh := hs.closed h.sparse hi
    rw [hback] at hh
    exact hh.elim (Ne.symm h.distinct) fun x => h.right x.2
  have h2 : partner e W ≠ 0 := fun hh => by rw [hh,hp] at hback; omega
  have h3 : partner e W ≠ 1 := fun hh => by rw [hh,h1] at hback; omega
  have h4 : partner e W ≠ a := fun hh => hno (.inl hh)
  refine ⟨?_,h.spacer,h.left,h.right,fun hi => hno (.inr ⟨h2,hi⟩)⟩
  have h5 := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
  grind

abbrev Bank := ℕ → Wiring
abbrev Address := ℕ → Wire
abbrev Job := ℕ × Wiring
abbrev Jobs := List Job

def call (B : Address) (j : Job) : Script := visit (B j.1).1 (B j.1).2 j.2

def batch (B : Address) (J : Jobs) := J.flatMap (call B)

def occupy (B : Address) (s : Bank) (i x : ℕ) := touches (B i).1 (s i) x

structure Ready (n : ℕ) (D : ℕ → Prop) (B : Address) (s : Bank) (W : Wiring) : Prop where
  cover : Matches n W
  pivot : partner 0 W = 1
  region : ∀ i, D i → Region n (B i).1 (B i).2 (s i)
  store : ∀ i, D i → Stores W (B i).1 (s i)
  disjoint : ∀ i j, D i → D j → i ≠ j → ∀ x, occupy B s i x → ¬ occupy B s j x

/-- A local command sequence may reorder or reorient the representation
of the matching at its own address. -/
structure Local (s : Bank) (j : Job) (t : Bank) : Prop where
  legal : legalWord (s j.1) j.2 = true
  sparse : Sparse (t j.1)
  result : SameMates (j.2.foldl step (s j.1)) (t j.1)
  other : ∀ i, i ≠ j.1 → s i = t i

variable {B : Address} {D : ℕ → Prop} {s t : Bank} {j : Job}

theorem Local.perm (h : Local s j t) (hu : Sparse (s j.1)) (i : ℕ) :
    (ends (s i)).Perm (ends (t i)) := by
  by_cases hi : i = j.1
  · subst i
    obtain ⟨hv,he,_⟩ := hu.run h.legal
    exact he.symm.trans (h.result.ends_perm hv h.sparse)
  · rw [h.other i hi]

theorem Local.occupy (h : Local s j t) (hu : Sparse (s j.1)) (i x : ℕ) :
    occupy B s i x ↔ occupy B t i x := by
  unfold Schedule.occupy touches
  rw [(h.perm hu i).mem_iff]

theorem Ready.single (h : Ready n D B s W) (hd : D j.1) (hl : Local s j t) :
    let word := compile W (call B j)
    legalWord W word = true ∧ Ready n D B t (word.foldl step W) := by
  let k := j.1
  let R := (compile W (call B j)).foldl step W
  have hr := h.region k hd
  have hu := hr.sparse
  have hs := h.store k hd
  have hsep := hr.separate h.cover h.pivot hs
  obtain ⟨_,hlegal,h0,_,hst,hother,_⟩ :=
    visit_local hs h.cover hu h.pivot rfl hsep hl.legal
  refine ⟨hlegal,⟨run_matches h.cover hlegal,h0,?_,?_,?_⟩⟩
  · intro i hi
    by_cases he : i = k
    · subst i
      exact hr.move hl.sparse (hl.perm hu k)
    · rw [← hl.other i he]
      exact h.region i hi
  · intro i hi
    by_cases he : i = k
    · subst i
      exact hst.replace hl.result (hl.result.ends_perm (hu.run hl.legal).1 hl.sparse)
        (fun _ _ => rfl)
    · rw [← hl.other i he]
      have hfree (x : ℕ) (hx : occupy B s i x) (hne : x ≠ 0) :
          partner x R = partner x W := by
        have hn := h.disjoint i k hi hd he x hx
        exact hother x (fun heq => hn (.inl heq)) (fun hm => hn (.inr ⟨hne,hm⟩))
      exact (h.store i hi).unchanged
        (hfree _ (.inl rfl) (by have := (h.region i hi).start; omega))
        (fun x hx hne => hfree _ (.inr ⟨hne,hx⟩) hne)
  · intro i l hi hj hne x hx hy
    exact h.disjoint i l hi hj hne x ((hl.occupy hu _ _).mpr hx) ((hl.occupy hu _ _).mpr hy)

inductive Valid (D : ℕ → Prop) : Bank → Jobs → Bank → Prop
  | nil (s : Bank) : Valid D s [] s
  | cons {s t u : Bank} {j : Job} {J : Jobs} (hd : D j.1) (hl : Local s j t)
      (hr : Valid D t J u) : Valid D s (j :: J) u

variable {u : Bank} {J K : Jobs}

theorem Valid.append (h : Valid D s J t) (g : Valid D t K u) : Valid D s (J ++ K) u := by
  induction h with
  | nil => exact g
  | cons hd hl _ ih => exact .cons hd hl (ih g)

theorem Valid.run (h : Valid D s J t) (hw : Ready n D B s W) :
    let word := compile W (batch B J)
    legalWord W word = true ∧ Ready n D B t (word.foldl step W) := by
  induction h generalizing W with
  | nil => exact ⟨rfl,hw⟩
  | cons hd hl _ ih =>
    obtain ⟨h1,h2⟩ := hw.single hd hl
    obtain ⟨h3,h4⟩ := ih h2
    simp only [batch,List.flatMap_cons,compile_append,legal_append,List.foldl_append]
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨h1,h3⟩,h4⟩

theorem batch_length (B : Address) (h : J ≠ []) : 4 ≤ (batch B J).length := by
  obtain ⟨j,J,rfl⟩ := List.exists_cons_of_ne_nil h
  simp [batch,call]
  omega

theorem Valid.closing (h : Valid D s J t) (hw : Ready n D B s W) (hn : J ≠ []) :
    Closing n W (compile W (batch B J)) := by
  obtain ⟨hl,hr⟩ := h.run hw
  refine ⟨hw.cover,hl,?_,hr.pivot.trans hw.pivot.symm⟩
  rw [compile_length]
  exact le_trans (by decide : 2 ≤ 4) (batch_length B hn)

def marker (B : Address) (J : Jobs) := 2 * (batch B J).length + 5

theorem Valid.marker_at {i : ℕ} {c : Wire} (h : Valid D s (J ++ [(i,[c])] ++ K) t)
    (hw : Ready n D B s W) :
    let w := (h.closing hw (by simp)).word
    ∃ k < w.cmds.length, marker B J = 2*k+3 ∧ target w.cmds k = c.1 ∧
      ∃ A, w.row ((batch B J).length+2) = A ∧
        w.row ((batch B J).length+3) = step A c := by
  let P := batch B J
  let a := (B i).1
  let e := (B i).2
  let S := P ++ [fromLabel e,toLabel a]
  let T := [plain (e,a),fromLabel 1] ++ batch B K
  let A := compile W S
  let F := compile ((A ++ [c]).foldl step W) T
  have he : batch B (J ++ [(i,[c])] ++ K) = S ++ [plain c] ++ T := by
    simp [S,P,T,a,e,batch,call,visit]
  have hx : compile W (batch B (J ++ [(i,[c])] ++ K)) = A ++ [c] ++ F := by
    rw [he,compile_append,compile_append]
    rfl
  have ha : A.length = (batch B J).length+2 := by simp [A,S,P]
  have hf : 1 ≤ F.length := by simp [F,T]
  obtain ⟨k,hk,hm,hc,h1,h2⟩ := (h.closing hw (by simp)).mark hx (by omega) hf
  rw [ha] at h1 h2 hm
  exact ⟨k,hk,by unfold marker; omega,hc,_,h1,h2⟩

end Schedule
end SmithOdd.Pairing
