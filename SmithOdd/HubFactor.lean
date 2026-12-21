module

public import SmithOdd.HubTour

/-! A connected spanning two-factor gives a Hamiltonian cycle with
exactly the selected edges. We prove this on the declared graph vertices. -/

@[expose] public section

namespace SmithOdd.Hub

open Cslib.Complexity

def ConnectedOn (G : Graph) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ f : ℕ → Bool, (∀ x y, R x y → f x = f y) →
    ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, f x = f y

structure Factor (G : Graph) (R : ℕ → ℕ → Prop) : Prop where
  symm : ∀ {x y}, R x y → R y x
  edge : ∀ {x y}, R x y → x ∈ G.vertices ∧ y ∈ G.vertices ∧ G.toSimpleGraph.Adj x y
  degree : ∀ x ∈ G.vertices, ∃ a b, a ≠ b ∧ ∀ y, R x y ↔ y = a ∨ y = b

variable {G : Graph} {R : ℕ → ℕ → Prop}

private theorem same_two {A B : ℕ → Prop}
    (hA : ∃ a b, a ≠ b ∧ ∀ y, A y ↔ y = a ∨ y = b)
    (hB : ∃ a b, a ≠ b ∧ ∀ y, B y ↔ y = a ∨ y = b)
    (sub : ∀ y, A y → B y) (z : ℕ) : B z → A z := by
  obtain ⟨a,b,hab,ha⟩ := hA
  obtain ⟨c,d,hcd,hb⟩ := hB
  have h1 := (hb a).mp (sub a ((ha a).mpr (Or.inl rfl)))
  have h2 := (hb b).mp (sub b ((ha b).mpr (Or.inr rfl)))
  rw [ha,hb]
  grind

private theorem Factor.some_cycle (H : Factor G R) (hne : G.vertices ≠ []) :
    ∃ l, l.Nodup ∧ l ⊆ G.vertices ∧ 3 ≤ l.length ∧ (l : Cycle ℕ).Chain R := by
  classical
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨a,b,hab,hxy⟩ := H.degree x hx
  have hxa := (hxy a).mpr (Or.inl rfl)
  have hax := H.edge hxa
  let P : ℕ → Prop := fun n => ∃ p : List ℕ,
    p.Nodup ∧ p ⊆ G.vertices ∧ p.IsChain R ∧ p.length = n
  have h2 : P 2 := by
    refine ⟨[x,a],by simp [hax.2.2.ne],?_,List.isChain_pair.mpr hxa,rfl⟩
    intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact hx
    · exact hax.2.1
  have hle : 2 ≤ G.vertices.length := by
    obtain ⟨l,hl,hs,_,hl2⟩ := h2
    exact hl2 ▸ hl.length_le_of_subset hs
  obtain ⟨p,hp,hs,hc,hm⟩ := Nat.findGreatest_spec hle h2
  have hlen := (Nat.le_findGreatest hle h2).trans_eq hm.symm
  obtain ⟨u,v,t,rfl⟩ : ∃ u v t, p = u :: v :: t := by
    match p with
    | [] | [_] => simp at hlen
    | u :: v :: t => exact ⟨_,_,_,rfl⟩
  obtain ⟨w,hw,hu⟩ : ∃ w, w ≠ v ∧ R u w := by
    obtain ⟨c,d,hcd,he⟩ := H.degree u (hs (by simp))
    rcases (he v).mp hc.rel with rfl|rfl
    · exact ⟨_,hcd.symm,(he _).mpr (Or.inr rfl)⟩
    · exact ⟨_,hcd,(he _).mpr (Or.inl rfl)⟩
  have hwu := (H.edge hu).2.2.ne.symm
  have hwmem : w ∈ u :: v :: t := by
    by_contra h
    have hnd := hp.cons h
    have hsub : w :: u :: v :: t ⊆ G.vertices := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h'
      · exact (H.edge hu).2.1
      · exact hs h'
    have hP : P (w :: u :: v :: t).length :=
      ⟨_,hnd,hsub,List.IsChain.cons_cons (H.symm hu) hc,rfl⟩
    have hle' := Nat.le_findGreatest (hnd.length_le_of_subset hsub) hP
    rw [← hm,List.length_cons] at hle'
    exact (Nat.not_succ_le_self _) hle'
  have hwt := (List.mem_cons.mp ((List.mem_cons.mp hwmem).resolve_left hwu)).resolve_left hw
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hwt
  let q := u :: v :: (l ++ [w])
  have he : q ++ r = u :: v :: (l ++ w :: r) := by simp [q]
  rw [← he] at hp hs hc
  have hqr := hc.left_of_append
  refine ⟨q,hp.of_append_left, fun _ h => hs (List.mem_append_left r h),?_,?_⟩
  · simp [q]
  · change (u :: (v :: (l ++ [w]) ++ [u])).IsChain R
    change (u :: v :: (l ++ [w])).IsChain R at hqr
    simpa only [q,List.cons_append,List.append_assoc] using
      hqr.append (List.IsChain.singleton u) (by
        intro y hy z hz
        have hy' : y = w := by
          have he : (u :: v :: (l ++ [w])).getLast? = some w :=
            List.getLast?_eq_some_iff.mpr ⟨u :: v :: l,rfl⟩
          exact Option.some.inj (hy.symm.trans he)
        have hz' : z = u := (Option.some.inj hz).symm
        rw [hy',hz']
        exact H.symm hu)


theorem Factor.hamiltonian (H : Factor G R) (hne : G.vertices ≠ [])
    (hc : ConnectedOn G R) :
    ∃ p, IsTour G p ∧ ∀ x y, Uses p x y ↔ R x y := by
  obtain ⟨p,hp,hs,hl,hchain⟩ := H.some_cycle hne
  let g : Graph := ⟨p,G.edges⟩
  have ht : IsTour g p :=
    ⟨hp,fun _ => Iff.rfl,hl,Cycle.chain_mono (a := R) (b := G.toSimpleGraph.Adj) (fun _ _ h => (H.edge h).2.2) _ hchain⟩
  have sub : ∀ x y, Uses p x y → R x y := by
    intro x y h
    obtain ⟨a,b,t,hr,he⟩ := Cut.edge_start (le_trans (by decide) hl) h
    have hch := hchain
    rw [Cycle.coe_eq_coe.mpr hr,Cycle.chain_coe_cons] at hch
    have hab : R a b := hch.rel
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hab
    · exact H.symm hab
  have closed (x : ℕ) (hx : x ∈ p) := same_two (two_neighbors ht hx)
    (H.degree x (hs hx)) (sub x)
  let f := fun x : ℕ => decide (x ∈ p)
  have hf : ∀ x y, R x y → f x = f y := by
    intro x y h
    rw [Bool.eq_iff_iff]; simp only [f,decide_eq_true_eq]
    exact ⟨fun hx => (Cut.endpoints ht (closed x hx y h)).2.1,
      fun hy => (Cut.endpoints ht (closed y hy x (H.symm h))).2.1⟩
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (l := p) (by omega)
  have contains (x : ℕ) (hx : x ∈ G.vertices) : x ∈ p := by
    have he := hc f hf x hx z (hs hz)
    rw [Bool.eq_iff_iff] at he
    simpa only [f,decide_eq_true_eq,hz,iff_true] using he
  exact ⟨p,⟨hp,fun v => ⟨fun h => hs h,contains v⟩,hl,ht.2.2.2⟩,
    fun x y => ⟨sub x y,fun h => closed x (contains x (H.edge h).1) y h⟩⟩

theorem tour_connected {p : List ℕ} (hp : IsTour G p) : ConnectedOn G (Uses p) := by
  intro f hf x hx y hy
  have hchain : (p : Cycle ℕ).Chain (fun a b => f a = f b) := by
    have he : ∀ e ∈ tourEdges p,
        Sym2.lift ⟨fun a b => f a = f b,fun a b => propext eq_comm⟩ e := by
      intro e h
      induction e using Sym2.inductionOn with
      | mk a b => exact hf a b h
    exact (Cut.all_edges_iff _ _).mp he
  have hc : p.IsChain (fun a b => f a = f b) := by
    cases p with
    | nil => exact .nil
    | cons a t =>
      rw [Cycle.chain_coe_cons, ← List.cons_append] at hchain
      exact hchain.left_of_append
  have aux {l : List ℕ} (hl : l.IsChain (fun a b => f a = f b))
      {u v : ℕ} (hu : u ∈ l) (hv : v ∈ l) : f u = f v := by
    induction l generalizing u v with
    | nil => simp at hu
    | cons a l ih =>
      cases l with
      | nil => simp at hu hv; rw [hu,hv]
      | cons b t =>
        have he := hl.rel
        have ht := (List.isChain_cons_cons.mp hl).2
        rcases List.mem_cons.mp hu with rfl|hu' <;> rcases List.mem_cons.mp hv with rfl|hv'
        · rfl
        · exact he.trans (ih ht (by simp) hv')
        · exact (ih ht hu' (by simp)).trans he.symm
        · exact ih ht hu' hv'
  exact aux hc ((hp.2.1 _).mpr hx) ((hp.2.1 _).mpr hy)

end SmithOdd.Hub
