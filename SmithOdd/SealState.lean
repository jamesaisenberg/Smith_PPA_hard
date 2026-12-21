module

public import SmithOdd.Seal

/-! What changes if a compulsory wire becomes an internal chord?
A state that keeps the chord must have existed before the change. Conversely
every old state except the two removed port families survives. This
distinguishes the construction from simply adding a compulsory wire. -/

@[expose] public section
namespace SmithOdd.Hub.Seal
open Cslib.Complexity
variable (D : Seal) {x y z : ℕ} {m : ℕ → ℕ → Prop} {f : ℕ → Bool}

theorem port_iff : z ∈ D.wiring.layout.ports ↔
    z ∈ D.W.layout.ports ∧ z ≠ D.i ∧ z ≠ D.j := by
  change z ∈ D.ports.toFinset ↔ z ∈ D.W.P.toFinset ∧ _
  rw [List.mem_toFinset,List.mem_toFinset,D.ports_iff]

theorem core_adj (hx : x ∈ D.W.layout.core) (hy : y ∈ D.W.layout.core) :
    D.wiring.layout.M.graph.toSimpleGraph.Adj x y ↔
    D.W.layout.M.graph.toSimpleGraph.Adj x y ∨
    (x = D.a ∧ y = D.b) ∨ (x = D.b ∧ y = D.a) := by
  have h₁ := List.mem_toFinset.mp hx
  have h₂ := List.mem_toFinset.mp hy
  change D.wiring.expanded.toSimpleGraph.Adj x y ↔ D.W.expanded.toSimpleGraph.Adj x y ∨ _
  rw [D.wiring.central_adj h₁ h₂,D.W.central_adj h₁ h₂]
  exact D.adj x y

theorem match_iff :
    D.wiring.layout.MatchingExcept m z ∧ ¬m D.a D.b ↔
    D.W.layout.MatchingExcept m z := by
  constructor
  · rintro ⟨h,hk⟩
    refine ⟨?_,h.symm,h.uncovered,h.cover⟩
    intro u v hm
    obtain ⟨hu,hv,ha⟩ := h.internal hm
    refine ⟨hu,hv,?_⟩
    rcases (D.core_adj hu hv).mp ha with he|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he
    · exact (hk hm).elim
    · exact (hk (h.symm hm)).elim
  · intro h
    refine ⟨⟨?_,h.symm,h.uncovered,h.cover⟩,?_⟩
    · intro u v hm
      obtain ⟨hu,hv,ha⟩ := h.internal hm
      exact ⟨hu,hv,(D.core_adj hu hv).mpr (.inl ha)⟩
    · intro hm
      exact D.missing ((D.W.central_adj D.first D.second).mp (h.internal hm).2.2)

theorem respects_iff (hi : z ≠ D.i) (hj : z ≠ D.j) (hk : ¬ m D.a D.b) :
    D.wiring.layout.CoreRespects z m f ↔ D.W.layout.CoreRespects z m f := by
  have h₁ : D.i ∈ D.W.layout.ports := List.mem_toFinset.mpr D.port
  have ta : D.W.layout.tie z D.i = D.a := ite_eq_right hi.symm
  have tb : D.W.layout.tie z D.j = D.b := ite_eq_right hj.symm
  have hm : D.W.layout.mate D.i = D.j := rfl
  have hn : D.W.layout.mate D.j = D.i := D.W.mate_inv _ D.port
  constructor
  · rintro ⟨core,legs⟩
    have ha : D.a ∈ D.W.layout.core := List.mem_toFinset.mpr D.first
    have hb : D.b ∈ D.W.layout.core := List.mem_toFinset.mpr D.second
    have hab := core D.a ha D.b hb ((D.core_adj ha hb).mpr (.inr (.inl ⟨rfl,rfl⟩))) hk
    refine ⟨fun u hu v hv he => core u hu v hv ((D.core_adj hu hv).mpr (.inl he)),?_⟩
    intro w hw
    by_cases hwi : w = D.i
    · rw [hwi,hm,ta,tb]
      exact hab
    by_cases hwj : w = D.j
    · rw [hwj,hn,ta,tb]
      exact hab.symm
    exact legs w (D.port_iff.mpr ⟨hw,hwi,hwj⟩)
  · rintro ⟨core,legs⟩
    have hab := legs D.i h₁
    rw [hm,ta,tb] at hab
    refine ⟨?_,fun w hw => legs w (D.port_iff.mp hw).1⟩
    intro u hu v hv he hn'
    rcases (D.core_adj hu hv).mp he with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core u hu v hv h hn'
    · exact hab
    · exact hab.symm

theorem valid_iff (s : State) :
    s.Valid D.wiring.layout ∧ ¬s.missing D.a D.b ↔
    s.Valid D.W.layout ∧ s.port ≠ D.i ∧ s.port ≠ D.j := by
  constructor
  · rintro ⟨⟨hp,hc,hj⟩,hk⟩
    obtain ⟨h,hi,hj'⟩ := D.port_iff.mp hp
    exact ⟨⟨h,D.match_iff.mp ⟨hc,hk⟩,fun f hf =>
      hj f ((D.respects_iff hi hj' hk).mpr hf)⟩,hi,hj'⟩
  · rintro ⟨⟨hp,hc,hj⟩,hi,hj'⟩
    obtain ⟨hm,hk⟩ := D.match_iff.mpr hc
    exact ⟨⟨D.port_iff.mpr ⟨hp,hi,hj'⟩,hm,fun f hf =>
      hj f ((D.respects_iff hi hj' hk).mp hf)⟩,hk⟩

end SmithOdd.Hub.Seal
