module
public import SmithOdd.HubWiring
public import SmithOdd.ChordParity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Consume one designated pair of ports and add a single new *internal*
edge between their attachments. This changes the matching problem. Only
the degree promise and the polynomial cost of the operation are preserved. -/
@[expose] public section
namespace SmithOdd.Hub
open Cslib.Complexity Turing.MultiTapeTM

structure Seal where
  W : Wiring
  i : ℕ
  port : i ∈ W.P
  apart : W.attach i ≠ W.attach (W.mate i)
  missing : ¬ W.G.toSimpleGraph.Adj (W.attach i) (W.attach (W.mate i))

namespace Seal
variable (D : Seal)

abbrev j := D.W.mate D.i
abbrev a := D.W.attach D.i
abbrev b := D.W.attach D.j

theorem port' : D.j ∈ D.W.P := D.W.mate_mem _ D.port

theorem first : D.a ∈ D.W.G.vertices := D.W.attach_mem _ D.port
theorem second : D.b ∈ D.W.G.vertices := D.W.attach_mem _ D.port'

def core : Graph := ⟨D.W.G.vertices,(D.a,D.b)::D.W.G.edges⟩

def ports : List ℕ := D.W.P.filter (fun v => decide (v ≠ D.i) && decide (v ≠ D.j))

theorem ports_iff (z : ℕ) : z ∈ D.ports ↔ z ∈ D.W.P ∧ z ≠ D.i ∧ z ≠ D.j := by
  simp [ports]

theorem closed {z : ℕ} (h : z ∈ D.ports) : D.W.mate z ∈ D.ports := by
  obtain ⟨hz,hzi,hzj⟩ := (D.ports_iff _).mp h
  refine (D.ports_iff _).mpr ⟨D.W.mate_mem z hz,?_,?_⟩
  · intro he
    exact hzj ((D.W.mate_inv _ hz).symm.trans (congrArg D.W.mate he))
  · intro he
    exact hzi ((D.W.mate_inv _ hz).symm.trans
      ((congrArg D.W.mate he).trans (D.W.mate_inv _ D.port)))

theorem adj (x y : ℕ) : D.core.toSimpleGraph.Adj x y ↔
    D.W.G.toSimpleGraph.Adj x y ∨ (x = D.a ∧ y = D.b) ∨ (x = D.b ∧ y = D.a) := by
  have hd : D.a ≠ D.b := D.apart
  simp only [core,Graph.toSimpleGraph_adj,List.mem_cons,Prod.mk.injEq]
  grind

theorem neighbors (x : ℕ) :
    neighborhood D.core x =
      if x = D.a then insert D.b (neighborhood D.W.G x)
      else if x = D.b then insert D.a (neighborhood D.W.G x)
      else neighborhood D.W.G x := by
  have hd : D.a ≠ D.b := D.apart
  have h₁ := D.first
  have h₂ := D.second
  ext y
  rw [mem_neighborhood,D.adj]
  change y ∈ D.W.G.vertices ∧ _ ↔ _
  split_ifs <;> simp only [Finset.mem_insert,mem_neighborhood] <;> grind

def retained (x : ℕ) := D.ports.toFinset.filter fun z => D.W.attach z = x

theorem retained_iff (x z : ℕ) :
    z ∈ D.retained x ↔ (z ∈ D.W.P ∧ z ≠ D.i ∧ z ≠ D.j) ∧ D.W.attach z = x := by
  simp only [retained,Finset.mem_filter,List.mem_toFinset,ports_iff]

theorem attached (x : ℕ) :
    (D.W.P.toFinset.filter fun z => D.W.attach z = x) =
      if x = D.a then insert D.i (D.retained x)
      else if x = D.b then insert D.j (D.retained x)
      else D.retained x := by
  have hd : D.a ≠ D.b := D.apart
  have h₁ := D.port
  have h₂ := D.port'
  have ha : D.W.attach D.i = D.a := rfl
  have hb : D.W.attach D.j = D.b := rfl
  ext z
  rw [Finset.mem_filter,List.mem_toFinset]
  split_ifs <;> simp only [Finset.mem_insert,retained_iff] <;> grind

theorem cubic {x : ℕ} (hx : x ∈ D.core.vertices) :
    (neighborhood D.core x).card + (D.retained x).card + (if x = D.W.s then 1 else 0) = 3 := by
  have he := D.W.cubic x hx
  rw [D.attached] at he
  rw [D.neighbors]
  split_ifs at he ⊢
  all_goals first
    | assumption
    | have hn : D.b ∉ neighborhood D.W.G x := by
        rw [show x = D.a by assumption]
        exact fun h => D.missing (mem_neighborhood.mp h).2
      have hp : D.i ∉ D.retained x := by simp [retained_iff]
      rw [Finset.card_insert_of_notMem hn]
      rw [Finset.card_insert_of_notMem hp] at he
      omega
    | have hn : D.a ∉ neighborhood D.W.G x := by
        rw [show x = D.b by assumption]
        exact fun h => D.missing (mem_neighborhood.mp h).2.symm
      have hp : D.j ∉ D.retained x := by simp [retained_iff]
      rw [Finset.card_insert_of_notMem hn]
      rw [Finset.card_insert_of_notMem hp] at he
      omega

def wiring : Wiring where
  G := D.core
  h := D.W.h
  s := D.W.s
  P := D.ports
  mate := D.W.mate
  attach := D.W.attach
  start := D.W.start
  fresh := D.W.fresh
  outside z hz := D.W.outside _ ((D.ports_iff z).mp hz).1
  hub_free h := D.W.hub_free ((D.ports_iff _).mp h).1
  edges x y h := by
    rcases List.mem_cons.mp h with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨D.first,D.second⟩
    · exact D.W.edges _ _ e
  mate_mem _ hz := D.closed hz
  mate_ne z hz := D.W.mate_ne _ ((D.ports_iff z).mp hz).1
  mate_inv z hz := D.W.mate_inv _ ((D.ports_iff z).mp hz).1
  attach_mem z hz := D.W.attach_mem _ ((D.ports_iff z).mp hz).1
  cubic _ hx := D.cubic hx

theorem odd : AllOdd D.wiring.expanded := D.wiring.odd

/-- The initial pairing includes a provisional wire between the two tips.
No other port is changed. The expansion of the resulting object has one
internal chord and no hub ports at the chord ends. -/
def atChild (P : Paired) (k l r : ℕ) (hk : k ∈ P.B.children)
    (hh : ChordParity.Layout (P.B.size k) l r)
    (pair : P.mate (P.B.pos k l) = P.B.pos k r) : Seal := by
  have hr := hh.inside
  have hlr := hh.ordered
  have hl := lt_trans hlr hr
  have ho := hh.left
  have ho' := hh.right
  have hc := P.B.child hk
  have hk' := P.B.child_ne hk
  have hf : P.B.pos k l ∈ P.B.free := (P.B.pos_free hc hl).mpr ⟨by omega,by tauto⟩
  have left : P.wiring.attach (Paired.port (P.B.pos k l)) = P.B.pos k l :=
    Paired.base_port _
  have right : P.wiring.attach (P.wiring.mate (Paired.port (P.B.pos k l))) = P.B.pos k r := by
    change Paired.base (Paired.port (P.mate (Paired.base (Paired.port _)))) = _
    rw [Paired.base_port,Paired.base_port,pair]
  refine ⟨P.wiring,Paired.port (P.B.pos k l),P.port_mem.mpr hf,?_,?_⟩
  · rw [left,right,ne_eq,P.B.pos_eq hc hl hc hr]
    omega
  · rw [left,right]
    change ¬ P.B.core.toSimpleGraph.Adj _ _
    rw [P.B.pos_adj hc hl, P.B.pos_eq hc hr hc (P.B.prev_lt hl),
      P.B.pos_eq hc hr hc (P.B.next_lt hl)]
    unfold Board.prev Board.next
    split_ifs <;> omega

/-- A polynomial-time family of wirings remains efficient after adding
the internal edge, if the distinguished port can also be located in
polynomial time. -/
theorem efficient {α : Type} {enc : α ↪ List Bool} {F : α → Seal}
    (he : Efficient enc (fun x => (F x).W))
    (hi : ComputableInPolyTime (fun x => (F x).i) enc encNat) :
    Efficient enc (fun x => (F x).wiring) := by
  have ident := ComputableInPolyTime.id' (encIn := enc)
  have hj : ComputableInPolyTime (fun x => (F x).j) enc encNat :=
    he.mate.comp (ident.prod hi)
  have ha : ComputableInPolyTime (fun x => (F x).a) enc encNat :=
    he.attach.comp (ident.prod hi)
  have hb : ComputableInPolyTime (fun x => (F x).b) enc encNat :=
    he.attach.comp (ident.prod hj)
  have hp : ComputableInPolyTime (fun x => ((F x).W.G.vertices,(F x).W.G.edges))
      enc (encProd Double.encTour encEdgeList) := he.core.of_enc_eq fun _ => rfl
  have hg : ComputableInPolyTime (fun x => ((F x).W.G.vertices,
      ((F x).a,(F x).b)::(F x).W.G.edges)) enc (encProd Double.encTour encEdgeList) := by
    have hv := hp.fst'
    have hE := hp.snd'
    fun_prop
  refine ⟨hg.of_enc_eq (fun _ => rfl),he.hub,he.start,?_,he.mate,he.attach⟩
  change ComputableInPolyTime (fun x => (F x).ports) enc Double.encTour
  unfold ports
  apply ComputableInPolyTime.filterWithInput he.ports
  have h1 := hi.comp (ComputableInPolyTime.fst enc encNat)
  have h2 := hj.comp (ComputableInPolyTime.fst enc encNat)
  fun_prop

end Seal
end SmithOdd.Hub
