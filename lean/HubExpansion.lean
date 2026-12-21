import PortSet

/-! The graph construction for arbitrary paired ends. The two occurrences
at R map to the same core vertex but get different subdivision vertices.
The color test below applies before suppression of the junctions. -/
namespace SmithOdd.Short.Geometry.Frame
open Cslib.Complexity Hub Network Pairing
open Turing.MultiTapeTM ComputableInPolyTime

def port (a : ℕ) := 2*a+3
def decode (v : ℕ) := (v-3)/2
@[simp] theorem back (a : ℕ) : decode (port a) = a := by unfold decode port; omega
theorem injective : Function.Injective port := fun _ _ h => by unfold port at h; omega

variable (F : Frame)
def ports := F.ends.map port

@[simp] theorem port_mem (x : ℕ) : port x ∈ F.ports ↔ x ∈ F.ends := by
  simp [ports,injective.eq_iff]

theorem degree {x : ℕ} (hx : x ∈ F.core.vertices) :
    (neighborhood F.core x).card +
    (F.ports.toFinset.filter (fun z => F.atCore (decode z) = x)).card +
      (if x = 0 then 1 else 0) = 3 := by
  rw [ports,List.toFinset_map,Finset.filter_image,Finset.card_image_of_injective _ injective]
  simpa only [back] using F.cubic hx

variable {F} {E : Pairing.Wiring}
theorem partner_ne {a : ℕ} (hd : (Network.ends E).Nodup) (ha : a ∈ Network.ends E) :
    partner a E ≠ a := by
  intro he
  have hp := partner_mem ha
  rw [he] at hp
  have hn := (List.nodup_flatMap.mp hd).1 _ (hp.elim id id)
  exact (List.nodup_cons.mp hn).1 List.mem_cons_self

def expand (h : (Network.ends E).Perm F.ends) : Hub.Wiring where
  G := F.core
  h := 1
  s := 0
  P := F.ports
  mate v := port (partner (decode v) E)
  attach v := F.atCore (decode v)
  start := F.B.zero_core
  fresh := F.one_out
  outside x hx := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    intro hh
    have := F.B.even_label hh
    unfold port at this; omega
  hub_free := by simp [ports,port]
  edges _ _ := F.endpoints
  mate_mem x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back,port_mem]
    exact h.mem_iff.mp (Pairing.endpoints (partner_mem (h.mem_iff.mpr ha))).2
  mate_ne x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back,ne_eq,injective.eq_iff]
    exact partner_ne (h.nodup_iff.mpr F.nd) (h.mem_iff.mpr ha)
  mate_inv x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back,back,partner_inv (h.nodup_iff.mpr F.nd) (h.mem_iff.mpr ha)]
  attach_mem x hx := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [back]; exact F.ends_core ha
  cubic _ hx := F.degree hx

variable (F)
def redirect (a x : ℕ) := if x = a then 0 else F.atCore x

def kept (m : ℕ → ℕ → Prop) (g : Color ℕ) :=
  ∀ x ∈ F.core.vertices, ∀ y ∈ F.core.vertices, F.core.toSimpleGraph.Adj x y →
    ¬m x y → g x = g y

def joined (a : ℕ) (m : ℕ → ℕ → Prop) (W : Pairing.Wiring) :=
  ∀ g : Color ℕ, F.kept m g → Respects W (g ∘ F.redirect a) →
    Within F.core.vertices g (g 0)

variable {F} (h : (Network.ends E).Perm F.ends) (a : ℕ) (m : ℕ → ℕ → Prop)
theorem colors (g : Color ℕ) :
    (expand h).layout.CoreRespects (port a) m g ↔
    F.kept m g ∧ Respects E (g ∘ F.redirect a) := by
  have tie (i : ℕ) : (expand h).layout.tie (port a) (port i) = F.redirect a i := by
    change (if port i = port a then 0 else F.atCore (decode (port i))) = _
    simp [redirect,injective.eq_iff]
  have mate (i : ℕ) : (expand h).layout.mate (port i) = port (partner i E) := by
    change port (partner (decode (port i)) E) = _
    rw [back]
  have mem (i : ℕ) : port i ∈ (expand h).layout.ports ↔ i ∈ Network.ends E := by
    change port i ∈ F.ports.toFinset ↔ _
    rw [List.mem_toFinset,port_mem,h.mem_iff]
  constructor
  · rintro ⟨hc,hw⟩
    refine ⟨fun x hx y hy ha => hc _ (List.mem_toFinset.mpr hx) _ (List.mem_toFinset.mpr hy)
      (((expand h).central_adj hx hy).mpr ha),?_⟩
    rintro ⟨x,y⟩ he
    have hh := hw _ ((mem x).mpr (Pairing.endpoints (Or.inl he)).1)
    rw [mate,partner_of_mem (h.nodup_iff.mpr F.nd) (Or.inl he),tie,tie] at hh
    exact hh
  · rintro ⟨hc,hw⟩
    refine ⟨fun x hx y hy ha => hc _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy)
      (((expand h).central_adj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)).mp ha),?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rw [mate,tie,tie]
    rcases partner_mem (h.mem_iff.mpr hi) with he|he
    · exact hw _ he
    · exact (hw _ he).symm

theorem joined_iff :
    (expand h).layout.CoreJoined (port a) m ↔ F.joined a m E := by
  constructor
  · intro H g hg hw x hx
    exact H g ((colors h a m g).mpr ⟨hg,hw⟩) _ (List.mem_toFinset.mpr hx)
      _ (List.mem_toFinset.mpr F.B.zero_core)
  · intro H g hg x hx y hy
    obtain ⟨hc,hw⟩ := (colors h a m g).mp hg
    exact (H g hc hw _ (List.mem_toFinset.mp hx)).trans (H g hc hw _ (List.mem_toFinset.mp hy)).symm

end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.expand
#print axioms SmithOdd.Short.Geometry.Frame.joined_iff
