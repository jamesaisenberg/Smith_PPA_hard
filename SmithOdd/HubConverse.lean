module

public import SmithOdd.HubFactor
public import SmithOdd.Hub

/-! Converse to the hub classification. A chosen port and an omitted
matching specify a unique two-factor. It is a tour exactly when connected. -/

@[expose] public section

namespace SmithOdd.Hub.Layout

open Cslib.Complexity

variable (L : Layout)

def Dropped (a : ℕ) (m : ℕ → ℕ → Prop) (x y : ℕ) :=
  m x y ∨ s(x,y) = s(a,L.attach a) ∨
    ∃ z ∈ L.ports, z ≠ a ∧ s(x,y) = s(L.M.u,z)

def Selected (a : ℕ) (m : ℕ → ℕ → Prop) (x y : ℕ) :=
  x ∈ L.M.graph.vertices ∧ y ∈ neighborhood L.M.graph x ∧ ¬L.Dropped a m x y

variable {L} {a : ℕ} {m : ℕ → ℕ → Prop}

theorem MatchingExcept.drop_symm (hm : L.MatchingExcept m (L.attach a)) {x y : ℕ}
    (h : L.Dropped a m x y) : L.Dropped a m y x := by
  unfold Dropped at *
  rw [Sym2.eq_swap (a := y)]
  exact h.imp hm.symm id

theorem MatchingExcept.selected_symm (hm : L.MatchingExcept m (L.attach a)) {x y : ℕ}
    (h : L.Selected a m x y) : L.Selected a m y x := by
  obtain ⟨hx,hy,hkeep⟩ := h
  obtain ⟨hy,hxy⟩ := mem_neighborhood.mp hy
  exact ⟨hy,mem_neighborhood.mpr ⟨hx,hxy.symm⟩,fun hd => hkeep (hm.drop_symm hd)⟩

theorem MatchingExcept.hub (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    (y : ℕ) : L.Selected a m L.M.u y ↔ y = L.M.v ∨ y = a := by
  constructor
  · rintro ⟨_,hy,hkeep⟩
    rw [L.hub_neighbors,Finset.mem_insert] at hy
    rcases hy with hv|hport
    · exact Or.inl hv
    exact Or.inr (by
      by_contra hne
      exact hkeep (Or.inr (Or.inr ⟨y,hport,hne,rfl⟩)))
  · intro h
    refine ⟨L.M.hu,?_,?_⟩
    · rw [L.hub_neighbors,Finset.mem_insert]
      rcases h with h|rfl
      · exact Or.inl h
      · exact Or.inr ha
    · rintro (hm'|he|⟨z,hz,hne,he⟩)
      · exact L.hub_out (hm.internal hm').1
      · rcases Sym2.eq_iff.mp he with ⟨hu,_⟩|⟨hu,_⟩
        · exact L.port_ne_hub ha hu.symm
        · exact L.hub_out (hu.symm ▸ L.attach_mem _ ha)
      · have hn := L.port_ne_hub hz
        have hs := L.port_ne_start hz
        have hxy := Sym2.eq_iff.mp he
        grind

theorem drop_core (ha : a ∈ L.ports) {x : ℕ} (hx : x ∈ L.core) (y : ℕ) :
    L.Dropped a m x y ↔ m x y ∨ (x = L.attach a ∧ y = a) := by
  constructor
  · rintro (h|he|⟨z,hz,_,he⟩)
    · exact Or.inl h
    · rcases Sym2.eq_iff.mp he with ⟨h,_⟩|h
      · exact (L.disjoint _ ha (h ▸ hx)).elim
      · exact Or.inr h
    · rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
      · exact (L.hub_out (h ▸ hx)).elim
      · exact (L.disjoint _ hz (h ▸ hx)).elim
  · rintro (h|⟨rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl Sym2.eq_swap)

theorem MatchingExcept.drop_port (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    {z : ℕ} (hz : z ∈ L.ports) (y : ℕ) :
    L.Dropped a m z y ↔ y = (if z = a then L.attach z else L.M.u) := by
  constructor
  · rintro (h|he|⟨w,hw,hne,he⟩)
    · exact (L.disjoint _ hz (hm.internal h).1).elim
    · rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,_⟩
      · subst z
        simpa using h'
      · exact (L.disjoint _ hz (h.symm ▸ L.attach_mem _ ha)).elim
    · rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,h'⟩
      · exact (L.port_ne_hub hz h).elim
      · subst z
        simpa [hne] using h'
  · rintro rfl
    split
    · rename_i he
      subst z
      exact Or.inr (Or.inl rfl)
    · rename_i he
      exact Or.inr (Or.inr ⟨z,hz,he,Sym2.eq_swap⟩)

private theorem degree_of_one_drop {x : ℕ} (hx : x ∈ L.M.graph.vertices)
    (hcard : (neighborhood L.M.graph x).card = 3) {y : ℕ}
    (hy : y ∈ neighborhood L.M.graph x)
    (hd : ∀ z, L.Dropped a m x z ↔ z = y) :
    ∃ b c, b ≠ c ∧ ∀ w, L.Selected a m x w ↔ w = b ∨ w = c := by
  have he : ((neighborhood L.M.graph x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hy,hcard]
  obtain ⟨u,v,huv,h⟩ := Finset.card_eq_two.mp he
  refine ⟨u,v,huv,fun w => ?_⟩
  have hh := Finset.ext_iff.mp h w
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hh
  rw [← hh,Selected,hd]
  tauto

theorem MatchingExcept.factor (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports) :
    Factor L.M.graph (L.Selected a m) := by
  refine ⟨fun h => hm.selected_symm h,fun h => ⟨h.1,mem_neighborhood.mp h.2.1⟩,?_⟩
  intro x hx
  rcases L.vertices _ hx with rfl|hp|hc
  · exact ⟨_,_,(L.port_ne_start ha).symm,hm.hub ha⟩
  · apply degree_of_one_drop hx (L.port_degree hp) _ (hm.drop_port ha hp)
    rw [L.port_neighbors _ hp]
    split <;> simp
  · by_cases he : x = L.attach a
    · subst x
      have ht : L.attach a ∈ neighborhood L.M.graph a := by
        rw [L.port_neighbors _ ha]
        simp
      have hy := mem_neighborhood.mpr ⟨L.port_mem ha,(mem_neighborhood.mp ht).2.symm⟩
      apply degree_of_one_drop hx (L.core_degree _ hc) hy
      intro y
      rw [drop_core ha hc]
      simp [hm.uncovered y]
    · obtain ⟨y,hmy,hu⟩ := hm.cover _ hc he
      have hxy := hm.internal hmy
      have hy := mem_neighborhood.mpr ⟨L.declared _ hxy.2.1,hxy.2.2⟩
      apply degree_of_one_drop hx (L.core_degree _ hc) hy
      intro z
      rw [drop_core ha hc]
      exact ⟨fun h => hu z (h.resolve_right fun hh => he hh.1), by rintro rfl; exact Or.inl hmy⟩

theorem MatchingExcept.core_iff (_hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    {x y : ℕ} (hx : x ∈ L.core) (hy : y ∈ L.core) :
    L.Selected a m x y ↔ L.M.graph.toSimpleGraph.Adj x y ∧ ¬m x y := by
  have hn : y ≠ a := fun he => L.disjoint _ ha (he ▸ hy)
  simp only [Selected,mem_neighborhood,drop_core ha hx,L.declared _ hx,L.declared _ hy,hn,
    and_false,or_false,true_and]

theorem MatchingExcept.port_iff (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    {z : ℕ} (hz : z ∈ L.ports) (y : ℕ) :
    L.Selected a m z y ↔ (y = L.M.u ∧ z = a) ∨ y = L.mate z ∨ (y = L.attach z ∧ z ≠ a) := by
  have hmu := L.port_ne_hub (L.mate_mem _ hz)
  have hma : L.mate z ≠ L.attach z :=
    fun he => L.disjoint _ (L.mate_mem _ hz) (he.symm ▸ L.attach_mem _ hz)
  have htu : L.attach z ≠ L.M.u := fun he => L.hub_out (he ▸ L.attach_mem _ hz)
  simp only [Selected,L.port_mem hz, true_and,L.port_neighbors _ hz,Finset.mem_insert,
    Finset.mem_singleton,hm.drop_port ha hz]
  split <;> grind

theorem Exit.selected {p : List ℕ} (ha : L.Exit p a) (hp : L.Tour p) (x y : ℕ) :
    Uses p x y ↔ L.Selected a (L.Omitted p) x y := by
  have hm := ha.matching hp
  have hf := hm.factor ha.port
  by_cases h : x ∈ L.M.graph.vertices ∧ y ∈ L.M.graph.vertices
  · rcases L.vertices _ h.1 with rfl|hz|hx
    · exact (ha.hub y).trans (hm.hub ha.port y).symm
    · exact (ha.port_iff hp hz y).trans (hm.port_iff ha.port hz y).symm
    · rcases L.vertices _ h.2 with rfl|hz|hy
      · exact (show Uses p x L.M.u ↔ Uses p L.M.u x from ⟨Uses.symm,Uses.symm⟩).trans
          (((ha.hub x).trans (hm.hub ha.port x).symm).trans ⟨hf.symm,hf.symm⟩)
      · exact (show Uses p x y ↔ Uses p y x from ⟨Uses.symm,Uses.symm⟩).trans
          (((ha.port_iff hp hz x).trans (hm.port_iff ha.port hz x).symm).trans ⟨hf.symm,hf.symm⟩)
      · rw [hm.core_iff ha.port hx hy]
        exact ⟨fun hu => ⟨(Cut.endpoints hp.valid hu).2.2,fun ho => ho.2.2.2 hu⟩,
          fun he => by_contra fun hn => he.2 ⟨hx,hy,he.1,hn⟩⟩
  · exact ⟨fun hu => (h ⟨(mem_neighborhood.mp (used_neighbor hp.valid hu.symm)).1,
        (mem_neighborhood.mp (used_neighbor hp.valid hu)).1⟩).elim,
      fun hs => (h ⟨(hf.edge hs).1,(hf.edge hs).2.1⟩).elim⟩


/-- The effective endpoint of each port after suppression. The chosen
attachment is replaced by the entry vertex M.v. -/
def tie (L : Layout) (a z : ℕ) := if z = a then L.M.v else L.attach z

def CoreRespects (L : Layout) (a : ℕ) (m : ℕ → ℕ → Prop) (f : ℕ → Bool) :=
  (∀ x ∈ L.core, ∀ y ∈ L.core, L.M.graph.toSimpleGraph.Adj x y → ¬m x y → f x = f y) ∧
  (∀ z ∈ L.ports, f (L.tie a z) = f (L.tie a (L.mate z)))

def CoreJoined (L : Layout) (a : ℕ) (m : ℕ → ℕ → Prop) :=
  ∀ f : ℕ → Bool, L.CoreRespects a m f → ∀ x ∈ L.core, ∀ y ∈ L.core, f x = f y

/-- Project a coloring of the selected two-factor to the core. -/
theorem MatchingExcept.project (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    {f : ℕ → Bool} (hf : ∀ x y, L.Selected a m x y → f x = f y) :
    L.CoreRespects a m f ∧ f L.M.u = f L.M.v ∧
    ∀ z ∈ L.ports, f z = f (L.tie a z) := by
  have hmark := hf _ _ ((hm.hub ha L.M.v).mpr (Or.inl rfl))
  have hleg (z : ℕ) (hz : z ∈ L.ports) : f z = f (L.tie a z) := by
    unfold tie
    split
    · rename_i he
      exact (hf z _ ((hm.port_iff ha hz _).mpr (Or.inl ⟨rfl,he⟩))).trans hmark
    · rename_i he
      exact hf _ _ ((hm.port_iff ha hz _).mpr (Or.inr (Or.inr ⟨rfl,he⟩)))
  refine ⟨⟨?_,?_⟩,hmark,hleg⟩
  · intro x hx y hy hxy hn
    exact hf _ _ ((hm.core_iff ha hx hy).mpr ⟨hxy,hn⟩)
  · intro z hz
    rw [← hleg _ hz,← hleg _ (L.mate_mem _ hz)]
    exact hf _ _ ((hm.port_iff ha hz _).mpr (Or.inr (Or.inl rfl)))

def descend (L : Layout) (a x : ℕ) :=
  if x = L.M.u then L.M.v else if x ∈ L.ports then L.tie a x else x

@[simp] theorem descend_hub : L.descend a L.M.u = L.M.v := by simp [descend]

theorem descend_port {z : ℕ} (hz : z ∈ L.ports) : L.descend a z = L.tie a z := by
  simp [descend,L.port_ne_hub hz,hz]

theorem descend_core {x : ℕ} (hx : x ∈ L.core) : L.descend a x = x := by
  have hn : x ≠ L.M.u := fun he => L.hub_out (he ▸ hx)
  have hp : x ∉ L.ports := fun h => L.disjoint _ h hx
  simp [descend,hn,hp]

theorem descend_mem {x : ℕ} (hx : x ∈ L.M.graph.vertices) : L.descend a x ∈ L.core := by
  rcases L.vertices _ hx with rfl|hp|hc
  · rw [descend_hub]; exact L.start
  · rw [descend_port hp,tie]
    split
    · exact L.start
    · exact L.attach_mem _ hp
  · rw [descend_core hc]; exact hc

theorem MatchingExcept.extend (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    {f : ℕ → Bool} (hf : L.CoreRespects a m f) (x y : ℕ) (h : L.Selected a m x y) :
    f (L.descend a x) = f (L.descend a y) := by
  have hub {z : ℕ} (he : L.Selected a m L.M.u z) :
      f (L.descend a L.M.u) = f (L.descend a z) := by
    rcases (hm.hub ha _).mp he with rfl|rfl
    · rw [descend_hub,descend_core L.start]
    · rw [descend_hub,descend_port ha,tie,ite_eq_left rfl]
  have port {z u : ℕ} (hz : z ∈ L.ports) (he : L.Selected a m z u) :
      f (L.descend a z) = f (L.descend a u) := by
    rcases (hm.port_iff ha hz _).mp he with ⟨rfl,_⟩|rfl|⟨rfl,hne⟩
    · exact (hub (hm.selected_symm he)).symm
    · rw [descend_port hz,descend_port (L.mate_mem _ hz)]
      exact hf.2 _ hz
    · rw [descend_port hz,descend_core (L.attach_mem _ hz),tie,ite_eq_right hne]
  rcases L.vertices _ h.1 with rfl|hp|hx
  · exact hub h
  · exact port hp h
  · rcases L.vertices _ (hm.selected_symm h).1 with rfl|hp|hy
    · exact (hub (hm.selected_symm h)).symm
    · exact (port hp (hm.selected_symm h)).symm
    · obtain ⟨he,hn⟩ := (hm.core_iff ha hx hy).mp h
      rw [descend_core hx,descend_core hy]
      exact hf.1 _ hx _ hy he hn

theorem MatchingExcept.connected_iff (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports) :
    ConnectedOn L.M.graph (L.Selected a m) ↔ L.CoreJoined a m := by
  constructor
  · intro h f hf x hx y hy
    have he := h (f ∘ L.descend a) (hm.extend ha hf) _ (L.declared _ hx) _ (L.declared _ hy)
    simpa only [Function.comp_apply,descend_core hx,descend_core hy] using he
  · intro h f hf x hx y hy
    obtain ⟨hc,hh,hl⟩ := hm.project ha hf
    have eq (z : ℕ) (hz : z ∈ L.M.graph.vertices) : f z = f (L.descend a z) := by
      rcases L.vertices _ hz with rfl|hp|hs
      · rw [descend_hub]; exact hh
      · rw [descend_port hp]; exact hl _ hp
      · rw [descend_core hs]
    rw [eq x hx,eq y hy]
    exact h f hc _ (descend_mem hx) _ (descend_mem hy)


theorem Exit.core_joined {p : List ℕ} (ha : L.Exit p a) (hp : L.Tour p) :
    L.CoreJoined a (L.Omitted p) := by
  apply ((ha.matching hp).connected_iff ha.port).mp
  intro f hf
  exact tour_connected hp.valid f (fun x y hu => hf x y ((ha.selected hp x y).mp hu))

theorem MatchingExcept.exists_tour (hm : L.MatchingExcept m (L.attach a)) (ha : a ∈ L.ports)
    (hc : L.CoreJoined a m) :
    ∃ p, L.Tour p ∧ L.Exit p a ∧ L.Omitted p = m := by
  obtain ⟨p,hp,he⟩ := (hm.factor ha).hamiltonian (List.ne_nil_of_mem L.M.hu)
    ((hm.connected_iff ha).mpr hc)
  have hh (y : ℕ) := (he L.M.u y).trans (hm.hub ha y)
  refine ⟨p,⟨hp,(hh _).mpr (Or.inl rfl)⟩,⟨ha,hh⟩,?_⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨hx,hy,hxy,hn⟩
    by_contra hd
    exact hn ((he x y).mpr ((hm.core_iff ha hx hy).mpr ⟨hxy,hd⟩))
  · intro h
    obtain ⟨hx,hy,hxy⟩ := hm.internal h
    exact ⟨hx,hy,hxy,fun hu => ((hm.core_iff ha hx hy).mp ((he x y).mp hu)).2 h⟩

/-- Exact characterization, including the case of repeated attachment
labels. The vertex list itself can vary by rotation or reversal. -/
theorem characterization :
    (∃ p, L.Tour p ∧ L.Exit p a ∧ L.Omitted p = m) ↔
    a ∈ L.ports ∧ L.MatchingExcept m (L.attach a) ∧ L.CoreJoined a m := by
  constructor
  · rintro ⟨p,hp,ha,rfl⟩
    exact ⟨ha.port,ha.matching hp,ha.core_joined hp⟩
  · rintro ⟨ha,hm,hc⟩
    exact hm.exists_tour ha hc

end SmithOdd.Hub.Layout
