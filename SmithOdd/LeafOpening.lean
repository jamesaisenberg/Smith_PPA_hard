module
public import SmithOdd.LeafExterior

/-! Opening the exterior at the selector marker. Convert the virtual
row at the root to the actual cycle with the two missing links. All
other storage words remain passive. -/
@[expose] public section
namespace SmithOdd.Hub.Site
open Network Pairing

variable {D : Scheme} {C : ChordRing} (A : Site D C)

def exteriorWires := A.U ++ D.build.bridges

def AtMarker (b : ℕ → Bool) (f : Color ℕ) :=
  A.raw.Rest A.y A.exteriorWires ⟨A.y,1⟩ b f

theorem pin_end {i : ℕ} (hi : i ∈ positive C.r) :
    A.pin i ∈ ends (A.raw.wires ++ A.raw.bridges) := by
  change A.pin i ∈ ends ((Tape.rename A.label C.legs ++ A.U) ++ D.build.bridges)
  rw [ends_append,ends_append,Tape.rename_ends]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨i,C.cover.mem_iff.mpr (List.mem_append_left _ hi),A.socket (positive_mem.mp hi).2⟩))

theorem physical {b : ℕ → Bool} {f h : Color ℕ} (hf : A.AtMarker b f) (hb : A.Binds f h) :
    ∃ g, A.Exterior b g ∧ A.Binds g h ∧
      ((∀ x, A.raw.Outside A.y x → g x = g 0) → ∀ x, A.raw.Outside A.y x → f x = f 0) := by
  have hy := A.raw.B.child_ne A.child
  have hl := A.raw.B.bound _ A.child
  have h0 := A.raw.B.zero_lt A.raw.B.root
  have hor := hf.ring _ A.raw.B.root hy.symm
  rw [Move.atRing,ite_eq_right hy.symm,ite_eq_left (rfl : (0 : ℕ) = 0)] at hor
  obtain ⟨t,ht,he⟩ := (Mode.physical_iff (f := f ∘ A.raw.B.pos 0)
    (A.raw.B.long 0 A.raw.B.root) (A.raw.B.even 0 A.raw.B.root)
    (.inr (A.raw.B.odd _ A.child)) hl).mp hor
  let p := A.raw.B.pos 0
  let g : Color ℕ := fun x => if x = p 0 then t 0 else if x = p A.y then t A.y else f x
  have away (x : ℕ) (ha : x ≠ p 0) (hz : x ≠ p A.y) : g x = f x := by simp [g,ha,hz]
  have hz := away 0 (A.raw.B.pos_ne _ _).symm (A.raw.B.pos_ne _ _).symm
  have hw (x : ℕ) (hx : x ∈ ends (A.raw.wires ++ A.raw.bridges)) : g x = f x := by
    apply away
    · rintro rfl
      exact ((A.raw.B.pos_free A.raw.B.root h0).mp
        (A.raw.end_core _ hx (A.raw.B.pos_mem A.raw.B.root h0))).1 rfl
    · rintro rfl
      exact ((A.raw.B.pos_free A.raw.B.root hl).mp
        (A.raw.end_core _ hx (A.raw.B.pos_mem A.raw.B.root hl))).2 ⟨rfl,A.child⟩
  have root (k : ℕ) (hk : k < A.raw.B.size 0) : g (A.raw.B.pos 0 k) = t k := by
    simp only [g,p,A.raw.B.pos_eq A.raw.B.root hk A.raw.B.root h0,
      A.raw.B.pos_eq A.raw.B.root hk A.raw.B.root hl,true_and]
    split_ifs with h₁ h₂
    · rw [h₁]
    · rw [h₂]
    · exact (he.2 k hk (by tauto)).symm
  have child (i : ℕ) (hri : i ∈ A.raw.B.rings) (hn : i ≠ 0) (k : ℕ) (hk : k < A.raw.B.size i) :
      g (A.raw.B.pos i k) = f (A.raw.B.pos i k) :=
    away _ (fun e => hn ((A.raw.B.pos_eq hri hk A.raw.B.root h0).mp e).1)
      (fun e => hn ((A.raw.B.pos_eq hri hk A.raw.B.root hl).mp e).1)
  refine ⟨g,⟨?_,?_,?_⟩,⟨hz.trans hb.1,fun i hi => (hw _ (A.pin_end hi)).trans (hb.2 i hi)⟩,?_⟩
  · apply Raw.agree_on_ends hf.wires
    intro x hx
    apply hw
    change x ∈ ends ((A.assembly.W ++ A.U) ++ D.build.bridges)
    rw [List.append_assoc,ends_append]
    exact List.mem_append_right _ hx
  · intro i hri hn k hk hb'
    by_cases h : i = 0
    · subst i
      rw [root _ hk,root _ (A.raw.B.next_lt hk)]
      exact ht k hk hb'
    rw [child i hri h k hk,child i hri h _ (A.raw.B.next_lt hk)]
    have hrow := hf.ring i hri hn
    rw [Move.atRing,ite_eq_right hn,ite_eq_right h] at hrow
    rw [ite_eq_right h] at hb'
    exact (Mode.passive_iff (f := f ∘ A.raw.B.pos i) (A.raw.B.long i hri)
      (A.raw.B.even i hri)).mpr hrow k hk hb'
  · intro i hri hn h
    have ha : A.raw.B.parent i ≠ p 0 :=
      fun e => h ((A.raw.B.parent_ne A.raw.B.root h0 hri).mp e.symm).2.1.symm
    have hy' : A.raw.B.parent i ≠ p A.y :=
      fun e => hn ((A.raw.B.parent_ne A.raw.B.root hl hri).mp e.symm).2.1.symm
    rw [away _ ha hy',child i hri h _ (A.raw.B.zero_lt hri),hf.links i hri hn]
  · have hf0 : f (p 0) = f 0 := (hf.links 0 A.raw.B.root hy.symm).symm
    intro hc x hx
    by_cases h : x = p 0
    · rw [h,hf0]
    by_cases hy' : x = p A.y
    · rw [hy']; exact (he.1 hy).symm.trans hf0
    exact (away _ h hy').symm.trans ((hc _ hx).trans hz)

/-- It suffices to extend the open block in the ordinary reference
layout with the wires of y and the delegated pairs removed. -/
def Presents (b : ℕ → Bool) (E : Window) :=
  ∀ g, E.allows g → ∃ f,
    D.reference.Rest A.y A.exteriorWires ⟨A.y,1⟩ b f ∧ A.Binds f (g ∘ E.port) ∧
    ((∀ x, D.reference.Outside A.y x → f x = f 0) → ∀ i < E.width, g i = f 0)

theorem exposes {b : ℕ → Bool} {E : Window} (h : A.Presents b E) : A.Exposes b E := by
  intro g hg
  obtain ⟨f,hf,hb,hh⟩ := h g hg
  obtain ⟨t,ht,he,hs⟩ := A.physical (A.assembly.frame.rest hf) hb
  refine ⟨t,ht,he,?_⟩
  intro hc i hi
  exact (hh (fun x hx => hs hc x (A.assembly.frame.outside hx)) i hi).trans
    (hb.1.trans he.1.symm)

theorem base_covered (B : Site D ChordRing.base)
    (h : ∀ b, ∃ a t x, B.Presents b (Window.writer a t x)) : B.Covered := by
  intro b
  obtain ⟨a,t,x,hp⟩ := h b
  exact ⟨_,B.exposes hp,Window.base_cuts a t x⟩

end SmithOdd.Hub.Site
