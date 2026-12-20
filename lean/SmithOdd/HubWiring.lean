module
public import SmithOdd.HubBoard

/-! Realize a fixed-point-free pairing of the free legs of a board. -/

@[expose] public section
namespace SmithOdd.Hub
open Cslib.Complexity

namespace Board
variable (B : Board)

theorem even_label {x : ℕ} (hx : x ∈ B.core.vertices) : x % 2 = 0 := by
  rcases (B.mem_core _).mp hx with rfl|⟨i,_,k,_,rfl⟩
  · rfl
  · unfold pos
    omega

theorem neigh {x y : ℕ} : y ∈ neighborhood B.core x ↔ B.core.toSimpleGraph.Adj x y := by
  rw [mem_neighborhood]
  refine and_iff_right_of_imp ?_
  intro ha
  rcases (Graph.toSimpleGraph_adj.mp ha).2 with h|h
  · exact (B.endpoints h).2
  · exact (B.endpoints h).1

theorem zero_degree : (neighborhood B.core 0).card = 1 := by
  have he : neighborhood B.core 0 = {B.pos 0 0} := by
    ext y; rw [B.neigh,B.zero_adj,Finset.mem_singleton]
  rw [he,Finset.card_singleton]

theorem free_degree {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i)
    (hfree : B.pos i k ∈ B.free) : (neighborhood B.core (B.pos i k)).card = 2 := by
  obtain ⟨hk0,hn⟩ := (B.pos_free hi hk).mp hfree
  refine Finset.card_eq_two.mpr ⟨_,_,(B.distinct hi hk).2.2,?_⟩
  ext y
  rw [B.neigh,B.pos_adj hi hk,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem busy_degree {i k : ℕ} (hi : i ∈ B.rings) (hk : k < B.size i)
    (hbusy : B.pos i k ∉ B.free) : (neighborhood B.core (B.pos i k)).card = 3 := by
  by_cases h : k = 0
  · subst k
    have hn : 0 ∉ B.children := fun hc => B.child_ne hc rfl
    refine Finset.card_eq_three.mpr ⟨_,_,_,(B.distinct hi hk).2.2,
      B.parent_out hi (B.prev_lt hk), B.parent_out hi (B.next_lt hk),?_⟩
    ext y
    rw [B.neigh,B.pos_adj hi hk,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    simp [hn]
  · have hv := by_contra (fun hn => hbusy ((B.pos_free hi hk).mpr ⟨h,hn⟩))
    obtain ⟨rfl,hc⟩ := hv
    refine Finset.card_eq_three.mpr ⟨_,_,_,(B.distinct hi hk).2.2,
      B.entry_out hc (B.prev_lt hk),B.entry_out hc (B.next_lt hk),?_⟩
    ext y
    rw [B.neigh,B.pos_adj hi hk,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    simp [h,hc]

end Board

/-- Wires external to the core specify a pairing of its free vertices. -/
structure Paired where
  B : Board
  mate : ℕ → ℕ
  closed : ∀ x ∈ B.free, mate x ∈ B.free
  distinct : ∀ x ∈ B.free, mate x ≠ x
  inverse : ∀ x ∈ B.free, mate (mate x) = x

namespace Paired

def port (x : ℕ) := x + 3

def base (z : ℕ) := z - 3

@[simp] theorem base_port (x : ℕ) : base (port x) = x := by simp [port,base]

@[simp] theorem port_inj {x y : ℕ} : port x = port y ↔ x = y := by simp [port]

variable (P : Paired)

def ports := P.B.free.map port

theorem outside {z : ℕ} (hz : z ∈ P.ports) : z ∉ P.B.core.vertices := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have he := P.B.even_label (P.B.free_core hx)
  intro hh
  have h := P.B.even_label hh
  unfold port at h
  omega

@[simp] theorem port_mem {x : ℕ} : port x ∈ P.ports ↔ x ∈ P.B.free := by simp [ports]

theorem filter_port (x : ℕ) :
    P.ports.toFinset.filter (fun z => base z = x) =
      if x ∈ P.B.free then {port x} else ∅ := by
  ext z
  rw [Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨hm,he⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    rw [base_port] at he
    subst y
    simp [hy]
  · split
    · simp only [Finset.mem_singleton]
      rintro rfl
      exact ⟨P.port_mem.mpr (by assumption),base_port _⟩
    · simp

theorem cubic {x : ℕ} (hx : x ∈ P.B.core.vertices) :
    (neighborhood P.B.core x).card + (P.ports.toFinset.filter (fun z => base z = x)).card +
      (if x = 0 then 1 else 0) = 3 := by
  rw [P.filter_port]
  rcases (P.B.mem_core _).mp hx with rfl|⟨i,hi,k,hk,rfl⟩
  · simp [P.B.zero_degree]
  · by_cases h : P.B.pos i k ∈ P.B.free
    · simp [h,P.B.free_degree hi hk h]
    · simp [h,P.B.busy_degree hi hk h]

def wiring : Wiring where
  G := P.B.core
  s := 0
  h := 1
  P := P.ports
  mate z := port (P.mate (base z))
  attach := base
  start := P.B.zero_core
  fresh h := by have := P.B.even_label h; omega
  outside _ hz := P.outside hz
  hub_free := by simp [ports,port]
  edges _ _ h := P.B.endpoints h
  mate_mem z hz := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [base_port]
    exact P.port_mem.mpr (P.closed _ hx)
  mate_ne z hz := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [base_port,ne_eq,port_inj]
    exact P.distinct _ hx
  mate_inv z hz := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [base_port,base_port,P.inverse _ hx]
  attach_mem z hz := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [base_port]
    exact P.B.free_core hx
  cubic _ hx := P.cubic hx

@[simp] theorem layout_core {x : ℕ} : x ∈ P.wiring.layout.core ↔ x ∈ P.B.core.vertices :=
  List.mem_toFinset

@[simp] theorem layout_ports {x : ℕ} : port x ∈ P.wiring.layout.ports ↔ x ∈ P.B.free :=
  List.mem_toFinset.trans P.port_mem

theorem layout_adj {x y : ℕ} (hx : x ∈ P.B.core.vertices) (hy : y ∈ P.B.core.vertices) :
    P.wiring.layout.M.graph.toSimpleGraph.Adj x y ↔ P.B.core.toSimpleGraph.Adj x y :=
  P.wiring.central_adj hx hy

end Paired
end SmithOdd.Hub
