module
public import SmithOdd.HubLine

/-! Connectivity under navigation. For the first entry and the last
exit the right exterior wire has switched to contact 1. During the local
computation, pivot 0 enters the active region directly. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule

open Network Function

variable {n a e i j x y : ℕ} {W U V Z : Wiring} {s : Bank} {D : ℕ → Prop} {B : Address}
  {f : Color ℕ} {d : Bank}

theorem Region.occupy (h : Region n a e U) : touches a U x ↔ a ≤ x ∧ x < e := by
  have hh := (h.span _).mp (endpoints (partner_mem h.sparse.zero)).2
  have h0 := h.sparse.ne h.sparse.zero
  unfold touches
  rw [h.span]
  omega

theorem Line.finish (h : Line n D B d) (hw : Ready n D B s W) :
    partner (n-2) W = n-1 := by
  have hn := h.width
  have h0 : 0 < n := by omega
  have hs : Sparse W := ⟨hw.cover.nodup,hw.cover.mem.mpr h0⟩
  have hm := hw.cover.mem.mpr (show n-2 < n by omega)
  have ht := hw.cover.mem.mp (endpoints (partner_mem hm)).2
  have hx := partner_inv hw.cover.nodup hm
  have hne := hs.ne hm
  have h1 : partner 1 W = 0 := mate_back hw.cover (by decide) hw.pivot
  by_cases hh : partner (n-2) W = 0
  · rw [hh,hw.pivot] at hx
    omega
  by_cases hh' : partner (n-2) W = 1
  · rw [hh',h1] at hx
    omega
  by_contra he
  obtain ⟨i,hi,h1',h2'⟩ := h.cover (partner (n-2) W) (by omega) (by omega)
  have hr := hw.region i hi
  have hu := (hw.store i hi).closed hr.sparse (hr.occupy.mpr ⟨h1',h2'⟩)
  rw [hx] at hu
  exact Nat.not_lt_of_ge (h.span i hi).2.2 (hr.occupy.mp hu).2

theorem Line.rest_view (h : Line n D B d) (hw : Ready n D B s W) : View n D B s W id :=
  ⟨hw.cover,hw.region,hw.store,fun _ _ => .inl rfl,h.finish hw⟩

theorem Line.rest (h : Line n D B d) (hw : Ready n D B s W) :
    acceptsLine n D d W ↔ Accepts D (judge B d) s := by
  refine ⟨h.necessary (h.rest_view hw),h.sufficient (h.rest_view hw) ?_⟩
  intro f hf h1 _ he _
  have hx : f 1 = f 0 := by simpa only [hw.pivot] using (follow_color hf 0).symm
  refine ⟨hx,?_⟩
  intro i hi
  induction i using WellFounded.induction (measure fun i => (B i).2).wf with
  | h i ih =>
    rw [he i hi,id]
    rcases h.left i hi with ha|⟨j,hj,hj'⟩
    · rw [ha,← h1,hx]
    · rw [← hj']
      exact ih j (show (B j).2 < (B i).2 from hj'.trans_lt (h.span i hi).2.1) hj

def detour (a e : ℕ) (b : Bool) (x : ℕ) :=
  if x = e then 1 else if x = a ∧ b then 0 else x

def turn (a : ℕ) (b : Bool) := if b then a else 0
def head (a : ℕ) (b : Bool) := if b then 0 else a

variable {b : Bool}

theorem Line.around (h : Line n D B d) (hi : D i)
    (he : ∀ j, D j → f (B j).2 = f (detour (B i).1 (B i).2 b (B j).1))
    (h1 : f 1 = f 2) (j : ℕ) (hj : D j) (hne : j ≠ i) : f (B j).2 = f 1 := by
  induction j using WellFounded.induction (measure fun j => (B j).2).wf with
  | h j ih =>
    have hij := h.apart j i hj hi hne
    have hsj := h.span j hj
    have hsi := h.span i hi
    have ha : (B j).1 ≠ (B i).1 := by omega
    rw [he j hj,detour]
    split
    · rfl
    rw [ite_eq_right (by tauto : ¬ ((B j).1 = (B i).1 ∧ b = true))]
    rcases h.left j hj with hj2|⟨k,hk,hk'⟩
    · rw [hj2,h1]
    · rw [← hk']
      apply ih k (show (B k).2 < (B j).2 from hk'.trans_lt hsj.2.1) hk
      grind

theorem Line.detour_ok (h : Line n D B d) (hi : D i)
    (v : View n D B s W (detour (B i).1 (B i).2 b))
    (ht : partner (turn (B i).1 b) W = (B i).2) :
    acceptsLine n D d W ↔ Accepts D (judge B d) s := by
  refine ⟨h.necessary v,h.sufficient v ?_⟩
  intro f hf h1 hz he hlast
  have hi' := h.span i hi
  have htail : f 1 = f 0 := by
    rw [← hz,← hlast,detour]
    split
    · rfl
    rw [ite_eq_right (by omega : ¬ (n-2 = (B i).1 ∧ b = true))]
    rcases h.last with hh|⟨j,hj,hj'⟩
    · rw [hh,h1]
    · rw [← hj']
      exact (h.around hi he h1 j hj (by grind)).symm
  refine ⟨htail,?_⟩
  intro j hj
  by_cases hj' : j = i
  · subst j
    cases b with
    | true => simpa [detour,show (B i).1 ≠ (B i).2 by omega] using he i hi
    | false => exact (congrArg f ht).symm.trans (follow_color hf _).symm
  exact (h.around hi he h1 j hj hj').trans htail

theorem Stores.of_pairs (hw : Matches n W) (hu : Sparse U) (hx : x ≠ partner 0 U)
    (h : partner x W = partner 0 U)
    (hp : ∀ i ∈ ends U, i ≠ 0 → partner i U ≠ 0 → partner i W = partner i U) :
    Stores W x U := by
  intro i hi
  by_cases hi0 : i = 0
  · simp [localName,hi0,hu.ne hu.zero,h]
  by_cases hz : partner i U = 0
  · simp only [localName,hi0,ite_false,hz,ite_true]
    have hh := partner_inv hu.nodup hi
    rw [hz] at hh
    exact hh ▸ mate_back hw hx h
  simp [localName,hi0,hz,hp i hi hi0 hz]

structure Moved {n : ℕ} (W V : Wiring) (a e : ℕ) (U : Wiring) (b : Bool) : Prop where
  turn : partner (Schedule.turn a b) V = e
  head : Stores V (Schedule.head a b) U
  tail : partner 1 V = partner e W
  keep : ∀ x, 1 < x → x < a ∨ e < x → x ≠ partner e W → partner x V = partner x W
  same : Matches n V

theorem Line.detour_view (h : Line n D B d) (hw : Ready n D B s W)
    (hi : D i) (hu : Region n (B i).1 (B i).2 U)
    (hm : Moved (n := n) W V (B i).1 (B i).2 U b) :
    View n D B (update s i U) V (detour (B i).1 (B i).2 b) := by
  have hsi := h.span i hi
  have hsep := (hw.region i hi).separate hw.cover hw.pivot (hw.store i hi)
  have hne : 1 ≠ partner (B i).2 W := by
    have hh := hsep.ext
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    tauto
  have htail : (B i).2 ≠ partner (B i).2 W := by
    have hh := hsep.ext
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    tauto
  have hkeep (x : ℕ) (hx : 1 < x) (ho : x < (B i).1 ∨ (B i).2 < x)
      (hp : partner x W ≠ (B i).2) : partner x V = partner x W :=
    hm.keep x hx ho fun heq => hp (heq.symm ▸ mate_back hw.cover htail rfl)
  refine ⟨hm.same,?_,?_,?_,?_⟩
  · intro j hj
    by_cases hij : j = i
    · simpa [hij] using hu
    · simpa [hij] using hw.region j hj
  · intro j hj
    unfold viewName
    by_cases hij : j = i
    · subst j
      rw [update_self,show detour (B i).1 (B i).2 b (B i).1 = head (B i).1 b by
        simp [detour,head,show (B i).1 ≠ (B i).2 by omega]]
      exact hm.head
    rw [update_of_ne hij]
    have hsj := h.span j hj
    have hside := h.apart j i hj hi hij
    have hs := hw.store j hj
    have hr := hw.region j hj
    have hx : (B j).1 ≠ (B i).1 := by omega
    have hleft : detour (B i).1 (B i).2 b (B j).1 ≠ partner 0 (s j) := by
      have hpa := (hr.span _).mp (endpoints (partner_mem hr.sparse.zero)).2
      have hpn := hr.sparse.ne hr.sparse.zero
      unfold detour
      split_ifs <;> omega
    apply Stores.of_pairs hm.same hr.sparse hleft
    · rw [← hs.start hr.sparse]
      by_cases hje : (B j).1 = (B i).2
      · simp [detour,hje,hm.tail]
      rw [show detour (B i).1 (B i).2 b (B j).1 = (B j).1 by simp [detour,hje,hx]]
      have hp := (hr.span _).mp (endpoints (partner_mem hr.sparse.zero)).2
      have hn := hr.sparse.ne hr.sparse.zero
      exact hkeep _ (by omega) (by omega) (by rw [hs.start hr.sparse]; omega)
    · intro x hm hx0 hp0
      have hxp := (hr.span x).mp hm
      have hpp := (hr.span _).mp (endpoints (partner_mem hm)).2
      have hst : partner x W = partner x (s j) := by
        simpa [localName,hx0,hp0] using hs x hm
      rw [hkeep x (by omega) (by omega) (by omega),hst]
  · intro j _
    unfold detour
    split_ifs <;> tauto
  · rw [detour]
    split
    next he => rw [hm.tail,← he,h.finish hw]
    next he =>
      rw [ite_eq_right (by omega : ¬ (n-2 = (B i).1 ∧ b = true))]
      rw [hkeep _ (by omega) (by omega) (by rw [h.finish hw]; omega),h.finish hw]

end SmithOdd.Pairing.Schedule
