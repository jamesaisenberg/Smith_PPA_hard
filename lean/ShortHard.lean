import ShortPoly

/-!
PPA-hardness of finding another full tape at the unique public center. Both
program endpoints reject, all private centers are isolated, and center slots
exhaust the tape. A geometric realization is a separate hypothesis.
-/
namespace SmithOdd.Short
open Undirected Pairing Pairing.Schedule Pairing.Net Turing.MultiTapeTM Cslib.Complexity
open Steps SmithOdd.Short.Tape

variable (M : Networks) (z : Known)
def Accepted (w : Name) := ∃ v : Setting, v 0 = false ∧
    bits v 0 (Tape.size M z) = w ∧ ∃ c ∈ Steps.run M z, c.target = 0 ∧ Steps.passes v c

def Another (w : Name) := Accepted M z w ∧ w ≠ publicTape M z (knownKey z)

theorem accepted_iff (w : Name) : Accepted M z w ↔
    ∃ s, change z.val s true false ∧ w = publicTape M z s := by
  constructor
  · rintro ⟨v,hv,rfl,c,hc,hzero,hpass⟩
    rw [(public_only M z c hc).mp hzero] at hpass
    exact ((verified M z hv).2.mp hpass)
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨u,hu,rfl,_⟩ := change_iff.mp hs
    exact ⟨setting M z (key z.val u),rfl,setting_bits M (key_length M hu),cv M z,
      by simp [Steps.run],rfl,(public_exact M z rfl).mpr (setting_hit M hs)⟩

theorem supplied : Accepted M z (publicTape M z (knownKey z)) :=
  (accepted_iff M z _).mpr ⟨_,startChange z,rfl⟩

theorem public_inverse (s : Name) (hs : change z.val s true false) :
    (publicTape M z s).take (leftSize z.val) = s := by
  obtain ⟨u,hu,rfl,_⟩ := change_iff.mp hs
  simp only [publicTape,leftTape,List.append_assoc,List.take_left' (key_length M hu)]

theorem another_iff (w : Name) : Another M z w ↔
    Find z (w.take (leftSize z.val)) ∧ publicTape M z (w.take (leftSize z.val)) = w := by
  rw [Another,accepted_iff]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,he⟩
    rw [public_inverse M z s hs]
    exact ⟨⟨hs,fun h => he (congrArg _ h)⟩,rfl⟩
  · rintro ⟨⟨hs,hne⟩,he⟩
    refine ⟨⟨_,hs,he.symm⟩,fun h => hne ?_⟩
    rw [h,public_inverse M z _ (startChange z)]

theorem reduction : SearchReducible encKnown encKnown Find (Another M) := by
  refine ⟨id,fun p => p.2.take (leftSize p.1.val),.id',read_poly,?_,
    fun a w h => ((another_iff M a w).mp h).1⟩
  intro a ha
  obtain ⟨s,hs⟩ := mem_searchDomain.mp ha
  refine mem_searchDomain.mpr ⟨publicTape M a s,(another_iff M a _).mpr ?_⟩
  rw [public_inverse M a s hs.1]
  exact ⟨hs,rfl⟩

theorem hard : SearchHard @PPA encKnown (Another M) := find_hard.trans (reduction M)

theorem exists_hard : ∃ N : Networks, SearchHard @PPA encKnown (Another N) ∧
    (∀ z, Accepted N z (publicTape N z (knownKey z))) ∧
    (∀ z, safe (Steps.run N z) ∧ (Steps.targets (Steps.run N z)).Nodup ∧
      ∀ i, i ∈ Steps.targets (Steps.run N z) ↔ i ≤ Tape.size N z) ∧
    (∀ z v, v 0 = false → Steps.Walk v (Steps.run N z) False False) ∧
    ComputableInPolyTime (fun z => publicTape N z (knownKey z)) encKnown encBits ∧
    ComputableInPolyTime (F N) encKnown encGates ∧
    ComputableInPolyTime (G N) encKnown encGates := by
  obtain ⟨N⟩ := uniform
  exact ⟨N,hard N,supplied N,fun a => ⟨verified_safe N a,unique N a,covered N a⟩,
    fun a _ hv => (verified N a hv).1,supplied_poly N,F_poly N,G_poly N⟩

end SmithOdd.Short
#print axioms SmithOdd.Short.exists_hard
