module
public import SmithOdd.Assembly

/-! Suppress all words simultaneously. The only remaining colors are
those on the auxiliary entry and the two ends of each wire junction. -/
@[expose] public section
namespace SmithOdd.Hub.Collection
open Network Pairing

variable (C : Collection) {d : Move} {b : ℕ → Bool} {r i : ℕ} {f : Color ℕ}

def term (d : Move) (f : Color ℕ) (i u : ℕ) :=
  if u = 0 then (if i = 0 ∨ i = d.ring then f 0 else f (C.loc 0 i)) else f (C.name i u)

def top (d : Move) (r : ℕ) (f : Color ℕ) :=
  if d.ring = 0 then Respects ((C.word 0).row r) (C.term d f 0) else
    let k := (d.ring-3)/2
    Respects ((C.word 0).inner k)
      (Tape.crossed 0 (target (C.word 0).cmds k) (C.term d f 0) (f (C.loc 0 d.ring)))

structure Testimony (d : Move) (b : ℕ → Bool) (r : ℕ) (f : Color ℕ) : Prop where
  wires : Respects (C.fixed ++ C.bridges) f
  root : C.top d r f
  child : ∀ i ∈ C.S.children, Respects ((C.word i).row (C.localRow d b r i)) (C.term d f i)


def TopPhase (d : Move) (r : ℕ) (f t : Color ℕ) :=
  if d.ring = 0 then Tape.Phase (C.word 0).cmds.length r t else
    Tape.Split (C.word 0).cmds.length ((d.ring-3)/2) (f (C.loc 0 d.ring)) t

theorem hidden_index (h : C.Routed) (hd : d.Valid C.S.board) (hn : d.ring ≠ 0) :
    (d.ring-3)/2 < (C.word 0).cmds.length ∧ d.ring = 2*((d.ring-3)/2)+3 := by
  obtain ⟨k,hk,he⟩ := h.hidden _ ((C.S.board.mem_rings.mp hd.1.1).resolve_left hn)
  omega

theorem top_iff (h : C.Routed) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) :
    C.top d r f ↔ ∃ t, (C.word 0).Colors (C.term d f 0) t ∧ C.TopPhase d r f t := by
  by_cases hn : d.ring = 0
  · rw [hn] at hr
    simp only [top,TopPhase,hn,ite_true]
    exact (C.word 0).realizes r hr _
  · simp only [top,TopPhase,ite_eq_right hn]
    exact ((C.word 0).spec.split_spec (C.hidden_index h hd hn).1).1

theorem child_loc (h : C.Routed) (hi : i ∈ C.S.children) (k : ℕ)
    (hk : k < (C.word i).size) : C.loc i k = C.S.board.pos i k :=
  h.direct i (C.S.board.child hi) k hk (fun hh => C.S.board.child_ne hi hh.1)

theorem child_phase (h : C.Routed) (hi : i ∈ C.S.children) :
    Ring.Uniform (C.word i).size (C.S.board.pos i) (C.trials d b r i) f ↔
    Tape.Phase (C.word i).cmds.length (C.localRow d b r i) (f ∘ C.loc i) := by
  rw [C.trial_child hi]
  unfold Tape.Phase Ring.Uniform
  simp only [id_eq,Function.comp_apply]
  exact forall_congr' fun u => forall_congr' fun v => forall_congr' fun huv =>
    forall_congr' fun hv => by rw [C.child_loc h hi v hv,C.child_loc h hi u (lt_trans huv hv)]; rfl

def Restore (d : Move) (f : Color ℕ) :=
  ∀ j ∈ C.S.children, f (C.S.board.pos 0 j) =
    if j = d.ring then f 0 else f (C.loc 0 j)

theorem term_eq (he : C.Restore d f) (hi : i ∈ C.S.board.rings) :
    C.term d f i = f ∘ C.name i := by
  funext u
  by_cases hu : u = 0
  · subst u
    rcases C.S.board.mem_rings.mp hi with rfl|hc
    · simp [term,C.pivot _ C.S.board.root,Board.parent]
    · simp [term,C.pivot_eq hc,he _ hc,C.S.board.child_ne hc]
  · simp [term,hu]

theorem root_agree (h : C.Routed) (he : C.Restore d f)
    {k : ℕ} (hk : k < (C.word 0).size) (hn : d.ring = 0 ∨ k ≠ d.ring) :
    f (C.S.board.pos 0 k) = f (C.loc 0 k) := by
  by_cases hc : k ∈ C.S.children
  · have hne := C.S.board.child_ne hc
    rw [he _ hc,ite_eq_right (by grind : k ≠ d.ring)]
  · rw [h.direct _ C.S.board.root _ hk (by tauto)]

theorem root_uniform (h : C.Routed) (hd : d.Valid C.S.board)
    (he : C.Restore d f) (h0 : f (C.S.board.pos 0 0) = f 0) :
    Ring.Uniform (C.word 0).size (C.S.board.pos 0) (C.trials d b r 0) f ↔
      C.TopPhase d r f (f ∘ C.loc 0) := by
  unfold TopPhase
  by_cases hn : d.ring = 0
  · rw [ite_eq_left hn,C.trial_root hn]
    unfold Tape.Phase Ring.Uniform
    simp only [id_eq,Function.comp_apply]
    exact forall_congr' fun u => forall_congr' fun v => forall_congr' fun huv =>
      forall_congr' fun hv => by
        rw [C.root_agree h he hv (.inl hn),C.root_agree h he (lt_trans huv hv) (.inl hn)]
        rfl
  · obtain ⟨hk,hj⟩ := C.hidden_index h hd hn
    have hc := (C.S.board.mem_rings.mp hd.1.1).resolve_left hn
    have ha : f (C.S.board.pos 0 d.ring) = f 0 := by simp [he _ hc]
    have aux {u v : ℕ} (hw : Ring.intact (C.word 0).size d.ring u v ∨
        Ring.bridged (C.word 0).size d.ring u v) : u ≠ d.ring ∧ v ≠ d.ring := by
      unfold Ring.intact Ring.bridged Word.size ringSize at hw
      split_ifs at hw <;> omega
    rw [ite_eq_right hn,C.trial_hidden hn]
    unfold Tape.Split
    rw [← hj]
    constructor
    · intro hu
      refine ⟨rfl,?_⟩
      intro u v huv hv hw
      obtain ⟨h1,h2⟩ := aux hw
      simp only [Function.comp_apply]
      rw [← C.root_agree h he hv (.inr h2),← C.root_agree h he (lt_trans huv hv) (.inr h1)]
      exact hu _ _ huv hv (.inr hw)
    · rintro ⟨_,hr⟩ u v huv hv (⟨rfl,rfl⟩|hw)
      · exact h0.trans ha.symm
      · obtain ⟨h1,h2⟩ := aux hw
        rw [C.root_agree h he hv (.inr h2),C.root_agree h he (lt_trans huv hv) (.inr h1)]
        exact hr _ _ huv hv hw

structure Trial (d : Move) (b : ℕ → Bool) (r : ℕ) (f : Color ℕ) : Prop where
  wires : Respects (C.fixed ++ C.bridges) f
  colors : ∀ i ∈ C.S.board.rings, (C.word i).Colors (f ∘ C.name i) (f ∘ C.loc i)
  rows : ∀ i ∈ C.S.board.rings, Ring.Uniform (C.word i).size (C.S.board.pos i)
      (C.trials d b r i) f

variable {C}

theorem Trial.entry (t : C.Trial d b r f) : f (C.S.board.pos 0 0) = f 0 := by
  have e := (t.colors _ C.S.board.root).1
  simp only [Function.comp_apply,C.entry _ C.S.board.root,C.pivot _ C.S.board.root] at e
  exact e

theorem Trial.child (t : C.Trial d b r f) (h : C.Routed)
    (hr : r ≤ (C.word d.ring).cmds.length+3) (hi : i ∈ C.S.children) :
    Respects ((C.word i).row (C.localRow d b r i)) (f ∘ C.name i) := by
  have hm := C.S.board.child hi
  exact ((C.word i).realizes _ (C.local_bound hr i) _).mpr
    ⟨_,t.colors i hm,(C.child_phase h hi).mp (t.rows i hm)⟩

theorem Trial.restore (t : C.Trial d b r f) (h : C.Routed)
    (hr : r ≤ (C.word d.ring).cmds.length+3) : C.Restore d f := by
  intro j hj
  split
  next he =>
    subst j
    have hn := C.S.board.child_ne hj
    have hrow := t.rows _ C.S.board.root
    rw [C.trial_hidden hn] at hrow
    have hl : d.ring < (C.word 0).size := by
      rw [C.length_eq C.S.board.root]; exact C.S.board.bound _ hj
    exact (hrow _ _ (Nat.pos_of_ne_zero hn) hl (.inl ⟨rfl,rfl⟩)).symm.trans t.entry
  next hn =>
    have hu := t.child h hr hj
    rw [localRow,ite_eq_right hn] at hu
    have e := h.idle _ hj _ _ hu
    rw [h.dummy f (respects_append.mp t.wires).2 j hj,← C.pivot_eq hj]
    exact e

theorem Trial.project (t : C.Trial d b r f) (h : C.Routed) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) : C.Testimony d b r f := by
  have he := t.restore h hr
  refine ⟨t.wires, (C.top_iff h hd hr).mpr ⟨f ∘ C.loc 0,?_,
    (C.root_uniform h hd he t.entry).mp (t.rows 0 C.S.board.root)⟩,?_⟩
  · rw [C.term_eq he C.S.board.root]
    exact t.colors _ C.S.board.root
  · intro i hi
    rw [C.term_eq he (C.S.board.child hi)]
    exact t.child h hr hi

theorem term_congr (h : C.Routed) {g : Color ℕ} (he : ∀ u ∈ C.base, g u = f u)
    (hi : i ∈ C.S.board.rings) (d : Move) :
    ∀ u < (C.word i).n, C.term d g i u = C.term d f i u := by
  intro u hu
  unfold term
  split_ifs with hz hn
  · exact he _ List.mem_cons_self
  · exact he _ (h.proxy i ((C.S.board.mem_rings.mp hi).resolve_left (by tauto)))
  · exact he _ (h.terminals i hi u hu hz)

theorem Trial.anchor (t : C.Trial d b r f) (h : C.Routed) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) (hc : Within C.base f (f 0)) :
    Within (C.S.board.core.vertices ++ ends C.bridges) f (f 0) := by
  have he := t.restore h hr
  have hf (i : ℕ) (hi : i ∈ C.S.board.rings) :
      ∀ u < (C.word i).n, (f ∘ C.name i) u = f 0 := by
    rw [← C.term_eq he hi]
    intro u hu
    unfold term
    split_ifs with hz hn
    · rfl
    · exact hc _ (h.proxy i ((C.S.board.mem_rings.mp hi).resolve_left (by tauto)))
    · exact hc _ (h.terminals i hi u hu hz)
  intro x hx
  rcases List.mem_append.mp hx with hv|hb
  · rcases (C.S.board.mem_core _).mp hv with rfl|⟨i,hi,k,hk,rfl⟩
    · rfl
    rw [← C.length_eq hi] at hk
    rcases C.S.board.mem_rings.mp hi with rfl|hj
    · have ht := (C.root_uniform h hd he t.entry).mp (t.rows 0 hi)
      by_cases hn : d.ring = 0
      · rw [TopPhase,ite_eq_left hn] at ht
        rw [hn] at hr
        rw [C.root_agree h he hk (.inl hn)]
        exact (C.word 0).row_anchor hr (t.colors _ hi) ht (hf _ hi) k hk
      · have hj := (C.S.board.mem_rings.mp hd.1.1).resolve_left hn
        rw [TopPhase,ite_eq_right hn] at ht
        by_cases hkd : k = d.ring
        · subst k; simp [he _ hj]
        · rw [C.root_agree h he hk (.inr hkd)]
          exact (C.word 0).split_anchor (C.hidden_index h hd hn).1 (t.colors _ hi) ht
            (hf _ hi) (hc _ (h.proxy _ hj)) k hk
    · rw [← C.child_loc h hj k hk]
      exact (C.word i).row_anchor (C.local_bound hr i) (t.colors _ hi)
        ((C.child_phase h hj).mp (t.rows i hi)) (hf _ hi) k hk
  · exact hc _ (List.mem_cons_of_mem _ hb)

theorem Testimony.choose (t : C.Testimony d b r f) (h : C.Routed) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) :
    ∃ s : ℕ → Color ℕ, (∀ i ∈ C.S.board.rings, (C.word i).Colors (C.term d f i) (s i)) ∧
      C.TopPhase d r f (s 0) ∧
      (∀ i ∈ C.S.children, Tape.Phase (C.word i).cmds.length (C.localRow d b r i) (s i)) := by
  classical
  obtain ⟨s,hs,ht⟩ := (C.top_iff h hd hr).mp t.root
  have hh : ∀ i, ∃ u, i ∈ C.S.children →
      (C.word i).Colors (C.term d f i) u ∧
        Tape.Phase (C.word i).cmds.length (C.localRow d b r i) u := by
    intro i
    by_cases hi : i ∈ C.S.children
    · obtain ⟨u,hu⟩ := ((C.word i).realizes _ (C.local_bound hr i) _).mp (t.child i hi)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨s,fun hc => (hi hc).elim⟩
  choose u hu using hh
  refine ⟨Function.update u 0 s,?_,by simpa,?_⟩
  · intro i hi
    rcases C.S.board.mem_rings.mp hi with rfl|hc
    · simpa
    · rw [Function.update_of_ne (C.S.board.child_ne hc)]; exact (hu _ hc).1
  · intro i hi
    rw [Function.update_of_ne (C.S.board.child_ne hi)]
    exact (hu _ hi).2

/-- Only the pivot/dummy pair uses the displaced root leg. All other
contacts of a child come from the junction list. -/
def visible (C : Collection) (d : Move) (u : ℕ) :=
  u ∈ C.base ∧ ∀ j ∈ C.S.children, j ≠ d.ring → u ≠ C.loc 0 j ∧ u ≠ C.name j 1

def Check (C : Collection) (d : Move) (b : ℕ → Bool) (r : ℕ) :=
  ∀ f, C.Testimony d b r f → ∀ u, C.visible d u → f u = f 0

/-- The displaced leg and its duplicate are a separate bridge, used
only by the two incident words. -/
structure Isolated (C : Collection) : Prop extends C.Routed where
  nz : ∀ j ∈ C.S.children, 0 ≠ C.loc 0 j ∧ 0 ≠ C.name j 1
  unique : ∀ i ∈ C.S.children, ∀ j ∈ C.S.children,
    C.loc 0 i = C.loc 0 j ∨ C.loc 0 i = C.name j 1 ∨ C.name i 1 = C.loc 0 j ∨
      C.name i 1 = C.name j 1 → i = j
  spare : ∀ i ∈ C.S.board.rings, ∀ u < (C.word i).n, u ≠ 0 → (i = 0 ∨ u ≠ 1) →
    ∀ j ∈ C.S.children, C.name i u ≠ C.loc 0 j ∧ C.name i u ≠ C.name j 1
  separate : ∀ e ∈ C.fixed ++ C.bridges, ∀ j ∈ C.S.children,
    (e.1 = C.loc 0 j ∨ e.1 = C.name j 1) ↔ (e.2 = C.loc 0 j ∨ e.2 = C.name j 1)

theorem Isolated.zero (h : C.Isolated) : C.visible d 0 :=
  ⟨List.mem_cons_self,fun _ hj _ => h.nz _ hj⟩

theorem Isolated.leg (h : C.Isolated) (hi : i ∈ C.S.children) (he : i = d.ring) :
    C.visible d (C.loc 0 i) := by
  refine ⟨h.proxy _ hi,?_⟩
  intro j hj hn
  exact ⟨fun e => hn ((h.unique _ hi _ hj (.inl e)).symm.trans he),
    fun e => hn ((h.unique _ hi _ hj (.inr (.inl e))).symm.trans he)⟩

theorem Isolated.rename (h : C.Isolated) (d : Move) (f s : Color ℕ) :
    ∃ g, (∀ u, C.visible d u → g u = f u) ∧
      (∀ j ∈ C.S.children, j ≠ d.ring → g (C.loc 0 j) = s j ∧ g (C.name j 1) = s j) ∧
      (Respects (C.fixed ++ C.bridges) f → Respects (C.fixed ++ C.bridges) g) := by
  classical
  let P (u j : ℕ) := j ∈ C.S.children ∧ j ≠ d.ring ∧ (u = C.loc 0 j ∨ u = C.name j 1)
  let g := fun u => if hp : ∃ j, P u j then s (Classical.choose hp) else f u
  have set (u j : ℕ) (hj : P u j) : g u = s j := by
    have he : ∃ i, P u i := ⟨_,hj⟩
    rw [show g u = s (Classical.choose he) by simp [g,he]]
    obtain ⟨hi,_,hx⟩ := Classical.choose_spec he
    exact congrArg s (h.unique _ hi _ hj.1 (by have := hj.2.2; grind))
  refine ⟨g,?_,?_,?_⟩
  · intro u hu
    have hn : ¬ ∃ j, P u j := by
      rintro ⟨j,hj,hne,he⟩
      exact he.elim (hu.2 j hj hne).1 (hu.2 j hj hne).2
    simp [g,hn]
  · intro j hj hn
    exact ⟨set _ _ ⟨hj,hn,.inl rfl⟩,set _ _ ⟨hj,hn,.inr rfl⟩⟩
  · intro hf e he
    have eq (j : ℕ) : P e.1 j ↔ P e.2 j :=
      and_congr_right (fun hj => and_congr_right (fun _ => h.separate _ he _ hj))
    by_cases hp : ∃ j, P e.1 j
    · obtain ⟨j,hj⟩ := hp
      exact (set _ _ hj).trans (set _ _ ((eq j).mp hj)).symm
    · have hn : ¬ ∃ j, P e.2 j := by simpa only [← eq] using hp
      simpa only [g,dite_eq_right hp,dite_eq_right hn] using hf e he

theorem Isolated.spare_visible (h : C.Isolated) (hi : i ∈ C.S.board.rings)
    {u : ℕ} (hu : u < (C.word i).n) (hn : u ≠ 0) (h1 : i = 0 ∨ u ≠ 1 ∨ i = d.ring) :
    C.visible d (C.name i u) := by
  refine ⟨h.terminals i hi u hu hn,?_⟩
  intro j hj hj'
  by_cases hb : i = 0 ∨ u ≠ 1
  · exact h.spare i hi u hu hn hb j hj
  · have he : u = 1 := by tauto
    subst u
    have hc := (C.S.board.mem_rings.mp hi).resolve_left (by tauto)
    have hm : i = d.ring := by tauto
    exact ⟨fun e => hj' ((h.unique _ hc _ hj (.inr (.inr (.inl e)))).symm.trans hm),
      fun e => hj' ((h.unique _ hc _ hj (.inr (.inr (.inr e)))).symm.trans hm)⟩

theorem Isolated.switch_child (h : C.Isolated) (t : C.Testimony d b r f) {g : Color ℕ}
    (he : ∀ u, C.visible d u → g u = f u) (hg : Respects (C.fixed ++ C.bridges) g)
    (hi : i ∈ C.S.children) :
    Respects ((C.word i).row (C.localRow d b r i)) (C.term d g i) := by
  have hm := C.S.board.child hi
  have hx := C.S.board.child_ne hi
  have hc := t.child i hi
  have ht := (C.word i).row_matches (C.localRow d b r i)
  by_cases hn : i = d.ring
  · apply (respects_congr _).mpr hc
    intro u hu
    unfold term
    by_cases hz : u = 0
    · simp [hz,hn,he _ h.zero]
    · simp [hz,he _ (h.spare_visible hm (ht.mem.mp hu) hz (.inr (.inr hn)))]
  · obtain ⟨hp,hs⟩ := extract ht.nodup (ht.mem.mpr (C.word i).pos)
    have hm1 : partner 0 ((C.word i).row (C.localRow d b r i)) = 1 := by
      let a := partner 0 ((C.word i).row (C.localRow d b r i))
      let u : Color ℕ := fun x => decide (x = 0 ∨ x = a)
      have hn' := (List.nodup_cons.mp (hp.nodup_iff.mp ht.nodup))
      have hu : Respects ((C.word i).row (C.localRow d b r i)) u := by
        apply (hs u).mpr
        refine ⟨by simp [u,a],?_⟩
        intro e he'
        obtain ⟨h1,h2⟩ := endpoints (Or.inl (show (e.1,e.2) ∈ _ from he'))
        have hv : ∀ x ∈ ends (removeAt 0 ((C.word i).row (C.localRow d b r i))), u x = false := by
          intro x hm'
          have hz := hn'.1
          have ha := (List.nodup_cons.mp hn'.2).1
          simp only [List.mem_cons] at hz
          simp [u,a]; grind
        exact (hv _ h1).trans (hv _ h2).symm
      rw [localRow,ite_eq_right hn] at hu
      have e := h.idle i hi _ _ hu
      simpa [u,a,eq_comm] using e
    rw [hm1] at hp hs
    have hd := List.nodup_cons.mp (hp.nodup_iff.mp ht.nodup)
    refine (hs _).mpr ⟨?_,(respects_congr ?_).mpr ((hs _).mp hc).2⟩
    · simpa [term,hx,hn] using h.dummy g (respects_append.mp hg).2 i hi
    · intro u hu
      have hz : u ≠ 0 := by rintro rfl; exact hd.1 (List.mem_cons_of_mem _ hu)
      have h1 : u ≠ 1 := by rintro rfl; exact (List.nodup_cons.mp hd.2).1 hu
      have hl : u < (C.word i).n := ht.mem.mp (hp.mem_iff.mpr (by simp [hu]))
      simp [term,hz,he _ (h.spare_visible hm hl hz (.inr (.inl h1)))]

/-- First choose the root coloring. Only then set the dummy colors
and extend the passive child words. -/
theorem Testimony.adjust (t : C.Testimony d b r f) (h : C.Isolated) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) :
    ∃ (g : Color ℕ) (s : ℕ → Color ℕ), (∀ u, C.visible d u → g u = f u) ∧ Respects (C.fixed ++ C.bridges) g ∧
    (∀ i ∈ C.S.board.rings, (C.word i).Colors (C.term d g i) (s i)) ∧
    C.TopPhase d r g (s 0) ∧
    (∀ i ∈ C.S.children, Tape.Phase (C.word i).cmds.length (C.localRow d b r i) (s i)) ∧
    ∀ j ∈ C.S.children, s 0 j = g (C.loc 0 j) := by
  classical
  obtain ⟨s0,hw,ht⟩ := (C.top_iff h.toRouted hd hr).mp t.root
  obtain ⟨g,he,hp,hg⟩ := h.rename d f s0
  have hw' := hg t.wires
  have he0 : (C.word 0).Colors (C.term d g 0) s0 := by
    apply ((C.word 0).colors_congr ?_ (fun _ _ => rfl)).mpr hw
    intro u hu
    by_cases hz : u = 0
    · simp [term,hz,he _ h.zero]
    · simp [term,hz,he _ (h.spare_visible C.S.board.root hu hz (.inl rfl))]
  have ht' : C.TopPhase d r g s0 := by
    unfold TopPhase at *
    split_ifs at ht ⊢
    · exact ht
    next hn =>
      rwa [he _ (h.leg ((C.S.board.mem_rings.mp hd.1.1).resolve_left hn) rfl)]
  have hc (i : ℕ) (hi : i ∈ C.S.children) :
      ∃ z, (C.word i).Colors (C.term d g i) z ∧
        Tape.Phase (C.word i).cmds.length (C.localRow d b r i) z :=
    ((C.word i).realizes _ (C.local_bound hr i) _).mp (h.switch_child t he hw' hi)
  choose! z hz using hc
  refine ⟨g,Function.update z 0 s0,he,hw',?_,by simpa,?_,?_⟩
  · intro i hi
    rcases C.S.board.mem_rings.mp hi with rfl|hi
    · simpa
    · rw [Function.update_of_ne (C.S.board.child_ne hi)]; exact (hz i hi).1
  · intro i hi
    rw [Function.update_of_ne (C.S.board.child_ne hi)]; exact (hz i hi).2
  · intro j hj
    rw [Function.update_self]
    by_cases hn : j = d.ring
    · subst j
      have hne := C.S.board.child_ne hj
      rw [TopPhase,ite_eq_right hne] at ht'
      have heq := ht'.1
      rwa [← (C.hidden_index h.toRouted hd hne).2] at heq
    · exact (hp j hj hn).1.symm

theorem Testimony.extend (t : C.Testimony d b r f) (h : C.Isolated) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) :
    ∃ F, C.Trial d b r F ∧ ∀ i, C.visible d i → F i = f i := by
  obtain ⟨g,s,he,hw,hc,ht,hp,hj⟩ := t.adjust h hd hr
  let value (i k : ℕ) := if i = 0 ∧ k = d.ring ∧ d.ring ≠ 0 then g 0 else s i k
  obtain ⟨z,hz,hpos⟩ := C.S.board.realize (g 0) value
  let F := fun i => if i ∈ C.S.board.core.vertices then z i else g i
  have hb (u : ℕ) (hu : u ∈ C.base) : F u = g u := by
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [F,hz]
    · simp [F,h.fresh _ hu]
  have h0 : F 0 = g 0 := hb _ List.mem_cons_self
  have hh (i : ℕ) (hi : i ∈ C.S.board.rings) (k : ℕ) (hk : k < (C.word i).size) :
      F (C.S.board.pos i k) = value i k := by
    rw [C.length_eq hi] at hk
    simp [F,C.S.board.pos_mem hi hk,hpos i hi k hk]
  have hrestore : C.Restore d F := by
    intro j hm
    have hl := C.S.board.bound _ hm
    rw [← C.length_eq C.S.board.root] at hl
    rw [hh _ C.S.board.root _ hl,h0,hb _ (h.proxy _ hm)]
    unfold value
    split_ifs <;> first | rfl | exact hj _ hm | have := C.S.board.child_ne hm; grind
  have hloc (i : ℕ) (hi : i ∈ C.S.board.rings) (k : ℕ) (hk : k < (C.word i).size) :
      (F ∘ C.loc i) k = s i k := by
    rw [Function.comp_apply]
    by_cases ht' : i = 0 ∧ k ∈ C.S.children
    · obtain ⟨rfl,hm⟩ := ht'
      rw [hb _ (h.proxy _ hm),hj _ hm]
    · rw [h.direct i hi k hk ht',hh _ hi k hk]; unfold value
      split
      next hbad =>
        have hd' := (C.S.board.mem_rings.mp hd.1.1).resolve_left hbad.2.2
        exact (ht' ⟨hbad.1,hbad.2.1.symm ▸ hd'⟩).elim
      · rfl
  have hcol (i : ℕ) (hi : i ∈ C.S.board.rings) :
      (C.word i).Colors (F ∘ C.name i) (F ∘ C.loc i) := by
    rw [← C.term_eq hrestore hi]
    exact ((C.word i).colors_congr (term_congr h.toRouted hb hi d) (hloc i hi)).mpr (hc i hi)
  have hwF : Respects (C.fixed ++ C.bridges) F := by
    apply (respects_congr _).mpr hw
    intro u hu
    rw [ends_append,List.mem_append] at hu
    exact hb _ (hu.elim (h.fixed _) (List.mem_cons_of_mem _))
  refine ⟨F,⟨hwF,hcol,?_⟩,fun i hi => (hb i hi.1).trans (he i hi)⟩
  intro i hi
  rcases C.S.board.mem_rings.mp hi with rfl|hm
  · have hentry := (hcol _ hi).1
    simp only [Function.comp_apply,C.pivot _ hi,C.entry _ hi] at hentry
    apply (C.root_uniform h.toRouted hd hrestore hentry).mpr
    unfold TopPhase at ht ⊢
    split_ifs at ht ⊢ with hn
    · intro u v huv hv he'
      simp only [id_eq]; rw [hloc _ hi _ (lt_trans huv hv),hloc _ hi _ hv]
      exact ht _ _ huv hv he'
    · refine ⟨?_,?_⟩
      · rw [← (C.hidden_index h.toRouted hd hn).2]; rfl
      · intro u v huv hv he'
        rw [hloc _ hi _ (lt_trans huv hv),hloc _ hi _ hv]
        exact ht.2 _ _ huv hv he'
  · apply (C.child_phase h.toRouted hm).mpr
    intro u v huv hv he'
    simp only [id_eq]; rw [hloc _ hi _ (lt_trans huv hv),hloc _ hi _ hv]
    exact hp i hm _ _ huv hv he'

theorem Trial.root_constant (t : C.Trial d b r f) (h : C.Isolated) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3)
    (hc : ∀ u, C.visible d u → f u = f 0) :
    ∀ k < (C.word 0).size, f (C.loc 0 k) = f 0 := by
  have he := t.restore h.toRouted hr
  have hf : ∀ u < (C.word 0).n, (f ∘ C.name 0) u = f 0 := by
    intro u hu
    by_cases hn : u = 0
    · subst u; rw [Function.comp_apply,C.pivot _ C.S.board.root]; rfl
    · exact hc _ (h.spare_visible C.S.board.root hu hn (.inl rfl))
  have ht := (C.root_uniform h.toRouted hd he t.entry).mp (t.rows 0 C.S.board.root)
  unfold TopPhase at ht
  split at ht
  next hn =>
    rw [hn] at hr
    exact (C.word 0).row_anchor hr (t.colors _ C.S.board.root) ht hf
  next hn =>
    have hj := (C.S.board.mem_rings.mp hd.1.1).resolve_left hn
    exact (C.word 0).split_anchor (C.hidden_index h.toRouted hd hn).1
      (t.colors _ C.S.board.root) ht hf (hc _ (h.leg hj rfl))

theorem run_check (h : C.Isolated) (hd : d.Valid C.S.board)
    (hr : r ≤ (C.word d.ring).cmds.length+3) :
    C.Run d b r ↔ C.Check d b r := by
  constructor
  · intro ha f t i hi
    obtain ⟨g,hg,he⟩ := t.extend h hd hr
    have hu := ha g hg.wires hg.colors hg.rows
    rw [← he _ hi,← he _ h.zero]
    rcases List.mem_cons.mp hi.1 with rfl|hm
    · rfl
    · exact hu _ (List.mem_append_right _ hm)
  · intro ha f hw hc ht
    have t : C.Trial d b r f := ⟨hw,hc,ht⟩
    have hv := ha f (t.project h.toRouted hd hr)
    have hu := t.root_constant h hd hr hv
    apply t.anchor h.toRouted hd hr
    intro i hi
    by_cases hs : C.visible d i
    · exact hv i hs
    · simp only [visible,hi,true_and,not_forall,exists_prop,not_and,ne_eq,not_not] at hs
      obtain ⟨j,hj,_,he⟩ := hs
      have hl := C.S.board.bound _ hj
      rw [← C.length_eq C.S.board.root] at hl
      have hj0 := hu j hl
      by_cases he' : i = C.loc 0 j
      · exact he' ▸ hj0
      · rw [he he',← h.dummy _ (respects_append.mp hw).2 _ hj]
        exact hj0

/-- An exit at either the root or a child tests exactly the displayed
matchings. All ring interiors and all passive dummy pairs have disappeared. -/
theorem exit_check (h : C.Isolated) (hd : d.Valid C.S.board) {k : ℕ}
    (hk : d.slot = 2*k+1) :
    C.Accept d b ↔ ¬ (C.Check d b k ↔ C.Check d b (k+1)) := by
  have hl := hd.1.2.1
  rw [← C.length_eq hd.1.1,Word.size,ringSize] at hl
  rw [C.active h.toWellPlaced hd hk,run_check h hd (by omega),run_check h hd (by omega)]

theorem idle_check (h : C.Isolated) (b : ℕ → Bool) :
    C.Accept ⟨0,0⟩ b ↔ C.Check ⟨0,0⟩ b ((C.word 0).endIndex (b 0)) := by
  have hd : Move.Valid ⟨0,0⟩ C.S.board :=
    ⟨⟨C.S.board.root,C.S.board.zero_lt C.S.board.root,fun _ => rfl,
      fun _ hc => C.S.board.child_ne hc rfl⟩,.inl rfl⟩
  rw [C.idle_iff,run_check h hd ((C.word 0).end_bound _)]

end SmithOdd.Hub.Collection
