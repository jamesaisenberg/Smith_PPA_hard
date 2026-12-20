module
public import SmithOdd.PlacementPoly

/-! Eliminate the physical labels. The remaining variables are a root
contact coloring and, when a child is active, the displaced leg. -/
@[expose] public section
namespace SmithOdd.Hub.Scheme
open Network Tape Pairing

variable (D : Scheme) {d : Move} {b : ℕ → Bool} {r : ℕ}
  {f g : Color ℕ} {q : Bool}

def top (d : Move) (r : ℕ) (g : Color ℕ) (q : Bool) :=
  if d.ring = 0 then Respects ((D.word 0).row r) g else
    let k := (d.ring-3)/2
    Respects ((D.word 0).inner k) (crossed 0 (target (D.word 0).cmds k) g q)

def child (d : Move) (g : Color ℕ) (q : Bool) (i u : ℕ) :=
  if u = 0 then g 0 else if u = 1 then (if i = d.ring then q else g 0)
    else g (D.input i u)

def row (d : Move) (b : ℕ → Bool) (r i : ℕ) :=
  if i = d.ring then r else (D.word i).endIndex (b i)

structure Witness (d : Move) (b : ℕ → Bool) (r : ℕ) (g : Color ℕ) (q : Bool) : Prop where
  fixed : Respects D.fixed g
  root : D.top d r g q
  store : ∀ i ∈ D.children, Respects ((D.word i).row (D.row d b r i)) (D.child d g q i)

def Uniform (d : Move) (g : Color ℕ) (q : Bool) :=
  (∀ u < (D.word 0).n, g u = g 0) ∧ (d.ring ≠ 0 → q = g 0)

def Pass (d : Move) (b : ℕ → Bool) (r : ℕ) :=
  ∀ g q, D.Witness d b r g q → D.Uniform d g q

def lift (d : Move) (g : Color ℕ) (q : Bool) (x : ℕ) :=
  if x % 8 = 5 ∨ x % 8 = 7 then (if x/8 = d.ring then q else g 0) else g (x/8)

@[simp] theorem lift_data (u : ℕ) : lift d g q (data u) = g u := by
  by_cases h : u = 0
  · simp [h, lift, data]
  · unfold lift data; rw [ite_eq_right h]; split_ifs <;> first | omega | congr 1; omega

@[simp] theorem lift_out (u : ℕ) : lift d g q (out u) = g u := by
  unfold lift out
  split_ifs <;> first | omega | congr 1; omega

@[simp] theorem lift_proxy (j : ℕ) :
    lift d g q (proxy j) = if j = d.ring then q else g 0 := by
  unfold lift proxy
  split_ifs <;> first | omega | rfl

@[simp] theorem lift_dummy (j : ℕ) :
    lift d g q (dummy j) = if j = d.ring then q else g 0 := by
  unfold lift dummy
  split_ifs <;> first | omega | rfl

@[simp] theorem lift_zero : lift d g q 0 = g 0 := lift_data (d := d) (q := q) 0

theorem lift_wires : Respects (D.build.fixed ++ D.build.bridges) (lift d g q) ↔
    Respects D.fixed g := by
  have e : lift d g q ∘ data = g := funext lift_data
  change Respects (rename data D.fixed ++ (D.ordinary ++ D.special)) _ ↔ _
  rw [respects_append,rename_respects,e]
  suffices Respects (D.ordinary ++ D.special) (lift d g q) by simp [this]
  intro e he
  rcases List.mem_append.mp he with h|h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> simp

theorem lift_root : D.build.term d (lift d g q) 0 = g := by
  funext u
  by_cases h : u = 0 <;> simp [Collection.term,build,name,h]

theorem lift_top (hd : d.Valid D.shape.board) :
    D.build.top d r (lift d g q) ↔ D.top d r g q := by
  unfold Collection.top top
  rw [D.lift_root]
  by_cases hn : d.ring = 0
  · simp only [hn,ite_true]; rfl
  · have hc := (D.shape.board.mem_rings.mp hd.1.1).resolve_left hn
    simp only [ite_eq_right hn,build,D.root_loc hc,lift_proxy,ite_true]

theorem lift_child {i : ℕ} (hi : i ∈ D.children) :
    D.build.term d (lift d g q) i = D.child d g q i := by
  funext u
  simp only [Collection.term,build,child,D.root_loc hi,lift_proxy,lift_zero,name,D.child_ne hi,
    false_or,↓reduceIte]
  split_ifs <;> simp_all only [lift_data,lift_dummy] <;> grind

theorem lift_iff (hd : d.Valid D.shape.board) :
    D.build.Testimony d b r (lift d g q) ↔ D.Witness d b r g q := by
  constructor
  · intro t
    refine ⟨D.lift_wires.mp t.wires,(D.lift_top hd).mp t.root,fun i hi => ?_⟩
    rw [← D.lift_child hi]; exact t.child i hi
  · intro t
    refine ⟨D.lift_wires.mpr t.fixed,(D.lift_top hd).mpr t.root,fun i hi => ?_⟩
    rw [D.lift_child hi]; exact t.store i hi


theorem data_visible {i : ℕ} (hi : i < (D.word 0).n) : D.build.visible d (data i) := by
  refine ⟨D.data_base hi,?_⟩
  intro j hj _
  simp only [build,D.root_loc hj,D.name_child hj]
  unfold data proxy dummy
  split <;> omega

theorem agree (hf : Respects D.build.bridges f) :
    ∀ x, D.build.visible d x →
      lift d (f ∘ data) (f (proxy d.ring)) x = f x := by
  intro x hx
  rcases (D.base_mem _).mp hx.1 with rfl|⟨u,hu,rfl|rfl⟩|⟨i,hi,hx'⟩
  · rfl
  · rw [lift_out]
    exact (hf (out u,data u) (List.mem_append_left _
      (List.mem_map_of_mem (positive_mem.mpr hu)))).symm
  · rw [lift_data]; rfl
  · have he : i = d.ring := by
      by_contra hn
      have := hx.2 i hi hn
      simp only [build,D.root_loc hi,D.name_child hi] at this
      tauto
    subst i
    rcases hx' with rfl|rfl
    · simp
    · rw [lift_dummy,ite_eq_left rfl]
      exact hf (proxy d.ring,dummy d.ring) (List.mem_append_right _ (List.mem_map_of_mem hi))

theorem project (hd : d.Valid D.shape.board) (t : D.build.Testimony d b r f) :
    D.Witness d b r (f ∘ data) (f (proxy d.ring)) := by
  have hf := (respects_append.mp t.wires).2
  have hw : Respects (D.build.fixed ++ D.build.bridges)
      (lift d (f ∘ data) (f (proxy d.ring))) := D.lift_wires.mpr
        ((rename_respects data D.fixed f).mp (respects_append.mp t.wires).1)
  have he := D.agree (d := d) hf
  apply (D.lift_iff hd).mp
  refine ⟨hw,?_,fun _ hi => D.isolated.switch_child t he hw hi⟩
  have hx (u : ℕ) (hu : u < (D.word 0).n) :
      D.build.term d (lift d (f ∘ data) (f (proxy d.ring))) 0 u = D.build.term d f 0 u := by
    by_cases hz : u = 0
    · subst u; rfl
    · simp only [Collection.term,ite_eq_right hz]
      exact he _ (D.isolated.spare_visible D.shape.board.root hu hz (.inl rfl))
  have h := t.root
  unfold Collection.top at h ⊢
  split_ifs at h ⊢
  · exact (respects_congr (fun u hu => hx u (((D.word 0).row_matches r).mem.mp hu))).mpr h
  next hn =>
    have hc := (D.shape.board.mem_rings.mp hd.1.1).resolve_left hn
    rw [he _ (D.isolated.leg hc rfl)]
    have hk := (D.build.hidden_index D.isolated.toRouted hd hn).1
    have hm := middle_matches (D.word 0).initial (D.word 0).legal ((d.ring-3)/2)
    have ha := target_bound (middle_matches (D.word 0).initial (D.word 0).legal _) ((D.word 0).spec.middle _ hk)
    apply (respects_congr ?_).mpr h
    intro u hu
    have hu' := hm.mem.mp hu
    unfold crossed
    by_cases h0 : u = 0
    · subst u; simp only [Function.update_self]; exact hx _ ha
    rw [Function.update_of_ne h0,Function.update_of_ne h0]
    by_cases hu1 : u = target (D.build.word 0).cmds ((d.ring-3)/2)
    · rw [hu1,Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hu1,Function.update_of_ne hu1]; exact hx _ hu'


theorem pass_iff (hd : d.Valid D.shape.board) :
    D.build.Check d b r ↔ D.Pass d b r := by
  constructor
  · intro h g q hw
    have hz := h _ ((D.lift_iff hd).mpr hw)
    constructor
    · intro i hi
      simpa only [lift_data,lift_zero] using hz _ (D.data_visible hi)
    · intro hn
      have hc := (D.shape.board.mem_rings.mp hd.1.1).resolve_left hn
      have he := hz _ (D.isolated.leg hc rfl)
      simpa only [build,D.root_loc hc,lift_proxy,ite_true,lift_zero] using he
  · intro h f t u hu
    obtain ⟨hc,hq⟩ := h _ _ (D.project hd t)
    rw [← D.agree (respects_append.mp t.wires).2 u hu]
    rcases (D.base_mem _).mp hu.1 with rfl|⟨i,hi,rfl|rfl⟩|⟨j,hj,rfl|rfl⟩
    · rfl
    · rw [lift_out]; exact hc i hi.2
    · rw [lift_data]; exact hc i hi.2
    · rw [lift_proxy]; split
      next he => exact hq (he ▸ D.child_ne hj)
      · rfl
    · rw [lift_dummy]; split
      next he => exact hq (he ▸ D.child_ne hj)
      · rfl

theorem exit (hd : d.Valid D.shape.board) {k : ℕ} (hk : d.slot = 2*k+1) :
    D.build.Accept d b ↔ ¬ (D.Pass d b k ↔ D.Pass d b (k+1)) := by
  rw [Collection.exit_check D.isolated hd hk,D.pass_iff hd,D.pass_iff hd]

theorem idle_pass (b : ℕ → Bool) :
    D.build.Accept ⟨0,0⟩ b ↔ D.Pass ⟨0,0⟩ b ((D.word 0).endIndex (b 0)) := by
  let B := D.shape.board
  have hd : Move.Valid ⟨0,0⟩ D.shape.board :=
    ⟨⟨B.root,B.zero_lt B.root,fun _ => rfl,fun _ hc => B.child_ne hc rfl⟩,.inl rfl⟩
  rw [Collection.idle_check D.isolated,D.pass_iff hd]; rfl

end SmithOdd.Hub.Scheme
