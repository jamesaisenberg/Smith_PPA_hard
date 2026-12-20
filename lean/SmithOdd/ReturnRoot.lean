module
public import SmithOdd.ReturnSlots

/-! Project the ordinary intervals at the instant the selector is
entered. Guard blocks are constant under the projection. A resting
block has the same mates as the original consecutive matching. -/
@[expose] public section
namespace SmithOdd.Undirected.ReturnPath
open Network Pairing Pairing.Schedule Tape Hub Hub.ReadPlan Hub.ReadChain Hub.ReadChain.Diagram

open MixedGrid (width count domain address routes initial)
open Grid (occ Rows)
variable {N i j u v y : ℕ} {r : Rows} {W : Pairing.Wiring} {B : Bank}
    {F : Block.ArraySpec} {q : Schedule.Event}

theorem adjacent.symm {a b n : ℕ} (h : adjacent n a b) : adjacent n b a := by
  unfold adjacent at *; grind

theorem mate {a e : ℕ} {U : Pairing.Wiring} {n : ℕ}
    (hu : Region n a e U) (hs : Stores W a U) (hi : a ≤ i) (hi' : i < e) :
    partner i W = localName a (partner (if i = a then 0 else i) U) := by
  by_cases h : i = a
  · subst i
    rw [ite_eq_left rfl]
    exact hs 0 hu.sparse.zero
  rw [ite_eq_right h]
  have hh := hs i ((hu.span i).mpr (.inr ⟨by omega,hi'⟩))
  have := hu.start
  rwa [localName,ite_eq_right (show i ≠ 0 by omega)] at hh

theorem initial_adjacent (hi : 2 ≤ i) (hj : i < Grid.left N) :
    adjacent (occ N r y).length (projection N r y i) (projection N r y (partner i (MixedGrid.initial N))) := by
  have hd := (MixedGrid.initial_matches N).nodup
  have ht := Grid.present (show i/2 < count N by unfold count; unfold Grid.left at hj; omega)
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with h|h
  · have he : partner i (MixedGrid.initial N) = i+1 := by
      apply partner_of_mem hd; left; rw [h]; exact ht
    rw [he]
    exact even_pair hi hj (by omega)
  have he : partner i (MixedGrid.initial N) = i-1 := by
    apply partner_of_mem hd; right; rw [h,Nat.add_sub_cancel]; exact ht
  rw [he]
  exact (show adjacent (occ N r y).length (projection N r y (i-1)) (projection N r y i) by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
      (even_pair (N := N) (y := y) (r := r) (show 2 ≤ i-1 by omega) (by omega) (by omega))).symm

def Clear (N : ℕ) (r : Rows) (y : ℕ) (q : Schedule.Event) :=
  ∀ j ∈ guards q, ∀ u ∈ occ N r y, u+6 ≤ Grid.left j ∨ Grid.left j+23 < u

theorem before_last (hj : j < N) :
    redirect (address N) N (address N j).1 = (address N j).1 := by
  simp only [redirect,address,ite_eq_right hj.ne,Grid.address,detour,Grid.left]
  split_ifs <;> simp only at * <;> omega

theorem ordinary_pair
    (hv : View (width N) (domain N) (address N) (middle (routes N F) q (rev q)) W
      (redirect (address N) N)) (hm : main q = N) (hg : Clear N r y q)
    (hi : 2 ≤ i) (hi' : i < Grid.left N) :
    adjacent (occ N r y).length (projection N r y i) (projection N r y (partner i W)) := by
  let j := (i-2)/24
  have hj : j < N := by unfold j; unfold Grid.left at hi'; omega
  have hj1 : Grid.left j ≤ i := by unfold j Grid.left; omega
  have hj2 : i < Grid.left j + 24 := by unfold j Grid.left; omega
  have ha : address N j = Grid.address j := ite_eq_right hj.ne
  have hr := hv.region j hj.le
  have hs := hv.store j hj.le
  rw [viewName,before_last hj,ha] at hs
  rw [ha] at hr
  by_cases h : j ∈ guards q
  · have ho : touches (Grid.left j) (middle (routes N F) q (rev q) j) i :=
      hr.occupy.mpr ⟨hj1,hj2⟩
    have ht := hr.occupy.mp (hs.closed hr.sparse ho)
    left
    exact (flat hj (hg j h) hj1 hj2).trans (flat hj (hg j h) ht.1 ht.2).symm
  have he : middle (routes N F) q (rev q) j = rest (routes N F) j := by
    rw [middle,hm,Function.update_of_ne hj.ne,holds,overlay,ite_eq_right h]
  rw [he] at hs hr
  have hw := MixedGrid.ready N F
  have hs' := hw.store j hj.le
  rw [ha] at hs'
  rw [mate hr hs hj1 hj2,← mate hr hs' hj1 hj2]
  exact initial_adjacent hi hi'

theorem other_end {a b : ℕ} (hw : (ends W).Nodup) (ha : a ∈ ends W) (he : partner a W = b) :
    partner b W = a := by
  have hm := partner_mem ha
  rw [he] at hm
  exact partner_of_mem hw hm.symm

theorem rest_pair
    (hv : Entered (width N) (domain N) (address N) (middle (routes N F) q (rev q)) W N u)
    (hm : main q = N) (hg : Clear N r y q) (hi : i ∈ ends W)
    (h0 : i ≠ 0) (ho : ¬ Inside (Grid.left N) (Grid.left N+38) i) :
    adjacent (occ N r y).length (projection N r y i) (projection N r y (partner i W)) := by
  have hw : width N = Grid.left N + 40 := by unfold width count Grid.left; omega
  have ht := hv.tie
  rw [address,ite_eq_left rfl] at ht
  change partner (Grid.left N) W = Grid.left N+38 at ht
  have hf := hv.view.finish
  have hr : redirect (address N) N (width N-2) = 1 := by
    simp only [redirect,detour,address,hw]
    split_ifs <;> first | rfl | omega
  rw [hr,show width N-1 = Grid.left N+39 by omega] at hf
  have h1 : projection N r y (Grid.left N+38) = projection N r y (Grid.left N) := by
    rw [finish_label]
    simp only [projection]; split_ifs <;> omega
  have h2 : projection N r y (Grid.left N+39) = projection N r y 1 := by
    simp only [projection]; split_ifs <;> omega
  have hn := hv.view.cover.mem.mp hi
  unfold Inside at ho
  rcases (show i = 1 ∨ i = Grid.left N ∨ i = Grid.left N+38 ∨ i = Grid.left N+39 ∨
      2 ≤ i ∧ i < Grid.left N by omega) with rfl|rfl|rfl|rfl|⟨ha,hb⟩
  · rw [hf]; exact .inl h2.symm
  · rw [ht]; exact .inl h1.symm
  · rw [other_end hv.view.cover.nodup (hv.view.cover.mem.mpr (by omega)) ht]
    exact .inl h1
  · rw [other_end hv.view.cover.nodup (hv.view.cover.mem.mpr (by omega)) hf]
    exact .inl h2
  exact ordinary_pair hv.view hm hg ha hb

theorem project_root
    (hv : Entered (width N) (domain N) (address N) (middle (routes N F) q (rev q)) W N u)
    (hm : main q = N) (hg : Clear N r y q) :
    projects (projection N r y)
      (W.filter fun e => decide (e.1 ≠ 0 ∧ ¬ Inside (Grid.left N) (Grid.left N+38) e.1))
      (exterior (occ N r y).length).wires := by
  rintro ⟨a,b⟩ he
  obtain ⟨he,h⟩ := List.mem_filter.mp he
  obtain ⟨ha,hb⟩ := of_decide_eq_true h
  have hp := rest_pair hv hm hg (endpoints (.inl he)).1 ha hb
  rw [partner_of_mem hv.view.cover.nodup (.inl he)] at hp
  exact hp

end SmithOdd.Undirected.ReturnPath
