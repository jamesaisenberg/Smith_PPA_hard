import PathPhysical
import ShortCommands
import CompactChain

/-! Connecting the two checked interfaces. The hypothesis on the global
matching word is precisely that its prefix tests form the visit trace. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Steps OddPath

def free (A : List Action) (j : ℕ) :=
  ∀ k i, j = 2*k+2 → target A k = some i → i = 0

variable (M : Networks) (z : Known)
variable {n : ℕ} [NeZero n] {W cmds D : Wiring} {v : Setting}

theorem public_hole (hv : v 0 = false)
    (hw : Matches n W) (hl : legalWord W cmds = true) (hd : Matches n D)
    (len : cmds.length = length (script M z))
    (ht : Trace v (start (cx M z)) (script M z) (start (cc M z)) (Steps.run M z)
        (fun k => Passes n (stateAt W cmds k) D))
    (j : ℕ) (loop : Bool) (s : ℕ → Bool) :
    free (script M z) j ∧
    Success (pin n 0) (fun i => pin n (Pairing.target cmds i))
      (fun i => pins n (stateAt W cmds i)) cmds.length (pins n D) j loop s ↔
    j = 124 ∧ loop = false ∧ (∀ i ≤ OddPath.T cmds.length, s i = omitEdge j i) ∧
    ∃ u, change z.val u true false ∧
      Pairing.Net.bits v 0 (Tape.size M z) = publicTape M z u := by
  have start_iff (c) : ok v (start c) ↔ old v c := by
    rw [start,ok_add,ok_list,ok_one]; rfl
  have h0 : ¬Passes n W D := by
    have h := ht.bounds.1
    rw [start_iff] at h
    exact mt h.mp (testX M z hv).1
  have hm : ¬Passes n (cmds.foldl step W) D := by
    have h := ht.bounds.2 cmds.length len.ge
    rw [start_iff] at h
    have he := last_walk M z hv
    rw [Walk] at he
    simpa [stateAt] using mt h.mp (fun a => he.1.mpr a)
  rw [word_iff hw hl hd h0 hm]
  have hc := public_change M z hv ht
  constructor
  · rintro ⟨hf,hl',hs,k,_,rfl,hk⟩
    have hp : target (script M z) k = some 0 := by
      cases h : target (script M z) k with
      | none =>
        have hh := ht.classify k
        rw [h] at hh
        exact (hh hk).elim
      | some i => rw [hf k i rfl h]
    obtain rfl := (public_target M z k).mp hp
    exact ⟨rfl,hl',hs,hc.mp hk⟩
  · rintro ⟨rfl,hl',hs,hu⟩
    have hp := (public_target M z 61).mpr rfl
    have hb : 61 < cmds.length := by
      by_contra! e
      rw [len] at e
      rw [target_bound _ _ e] at hp
      contradiction
    refine ⟨?_,hl',hs,61,hb,rfl,hc.mpr hu⟩
    intro k i he hi
    have : k = 61 := by omega
    subst k
    exact Option.some.inj (hi.symm.trans hp)

end SmithOdd.Short.Visits

#print axioms SmithOdd.Short.Visits.public_hole
#print axioms SmithOdd.Hub.CompactChain.layout
#print axioms SmithOdd.Hub.CompactChain.all_cuts
#print axioms SmithOdd.Hub.CompactChain.covered
