import HubExpansion

/-! Junctions need no vertex numbers in the core. Color the fixed wiring
on its own set of labels, then require equality with the core only at
the free ends. This also separates the two occurrences of the far end. -/
namespace SmithOdd.Short.Geometry.Frame
open Hub Network Pairing Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

variable (F : Frame)

def Test (W : Pairing.Wiring) (a : ℕ) (m : ℕ → ℕ → Prop) :=
  ∀ g t : Color ℕ, F.kept m g → Respects W t →
    (∀ x ∈ F.ends, t x = g (F.redirect a x)) →
    Within F.core.vertices g (g 0) ∧ Within (Network.ends W) t (g 0)

variable {F} {W D : Pairing.Wiring} {a : ℕ} {m : ℕ → ℕ → Prop}

theorem Test.clean (ht : F.Test W a m) : ¬ Detached F.ends W := by
  rintro ⟨t,hw,hb,i,hi,ht'⟩
  exact Bool.noConfusion (ht'.symm.trans
    ((ht (fun _ => false) t (fun _ _ _ _ _ _ => rfl) hw hb).2 i hi))

theorem test_iff {E : Pairing.Wiring} (hp : Projects F.ends W E) (a : ℕ) (m : ℕ → ℕ → Prop) :
    F.Test W a m ↔ F.joined a m E := by
  constructor
  · intro H g hg hw
    obtain ⟨t,ht,he⟩ := hp.extend _ hw
    exact (H g t hg ht he).1
  · intro H g t hg ht he
    have hr := hp.restrict t ht
    have ha : Respects E (g ∘ F.redirect a) := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy⟩ := Pairing.endpoints (Or.inl hxy)
      exact (he _ (hp.cover.mem_iff.mp hx)).symm.trans
        ((hr _ hxy).trans (he _ (hp.cover.mem_iff.mp hy)))
    have hm := H g hg ha
    refine ⟨hm,hp.anchor t _ ht ?_⟩
    intro x hx
    rw [he x hx]
    apply hm
    unfold redirect
    split
    · exact F.B.zero_core
    · exact F.ends_core hx

structure PairedEnds (F : Frame) where
  W : Pairing.Wiring
  D : Pairing.Wiring
  cover : Pairing.Layout F.ends W D
  clean : ¬ Detached F.ends (W ++ D)

namespace PairedEnds
variable (A : PairedEnds F)
def pairs := compress A.W A.D
theorem projection : Projects F.ends (A.W ++ A.D) A.pairs := (compress_spec A.cover A.clean).1
def wiring := expand A.projection.cover

theorem mem (x : ℕ) : x ∈ A.wiring.layout.ports ↔ ∃ a ∈ F.ends, port a = x := by
  change x ∈ F.ports.toFinset ↔ _
  rw [List.mem_toFinset,ports,List.mem_map]

theorem valid (d : Code) : (state d).Valid A.wiring.layout ↔
    ∃ a ∈ F.ends, d.1 = port a ∧
      A.wiring.layout.MatchingExcept (state d).missing (F.atCore a) ∧
      F.Test (A.W ++ A.D) a (state d).missing := by
  have ha (i : ℕ) : A.wiring.layout.attach (port i) = F.atCore i :=
    congrArg F.atCore (back i)
  have hj (i : ℕ) : A.wiring.layout.CoreJoined (port i) (state d).missing ↔
      F.Test (A.W ++ A.D) i (state d).missing :=
    (joined_iff A.projection.cover i _).trans (test_iff A.projection i _).symm
  change d.1 ∈ A.wiring.layout.ports ∧ A.wiring.layout.MatchingExcept (state d).missing
    (A.wiring.layout.attach d.1) ∧ A.wiring.layout.CoreJoined d.1 (state d).missing ↔ _
  rw [A.mem]
  constructor
  · rintro ⟨⟨i,hi,he⟩,hm,hc⟩
    rw [←he,ha] at hm
    rw [←he,hj] at hc
    exact ⟨i,hi,he.symm,hm,hc⟩
  · rintro ⟨i,hi,he,hm,hc⟩
    exact ⟨⟨i,hi,he.symm⟩,by rwa [he,ha],by rwa [he,hj]⟩

theorem hub_degree : (neighborhood A.wiring.expanded 1).card = F.ends.length + 1 := by
  change (neighborhood A.wiring.expanded A.wiring.h).card = _
  rw [A.wiring.hub_neighbors]
  have h : A.wiring.s ∉ A.wiring.P.toFinset := by
    intro hx
    exact A.wiring.outside _ (List.mem_toFinset.mp hx) A.wiring.start
  rw [Finset.card_insert_of_notMem h]
  change F.ports.toFinset.card + 1 = _
  rw [ports,List.toFinset_map,Finset.card_image_of_injective _ injective,
    List.toFinset_card_of_nodup F.nd]

end PairedEnds
end SmithOdd.Short.Geometry.Frame
#print axioms SmithOdd.Short.Geometry.Frame.PairedEnds.valid
