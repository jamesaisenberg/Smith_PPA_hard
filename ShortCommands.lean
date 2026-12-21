module

public import ShortTrace

@[expose] public section

/-! There is a unique public position and exactly one private position per
tape bit. This statement concerns the command sequence, including each of
the four framing operations added around every individual visit. -/
namespace SmithOdd.Short.Visits
open Undirected Short.Tape Pairing Pairing.Schedule Steps

def marks (P : List Action) := P.filterMap (fun a => marker a 2)

variable {v : Setting} {H J : Bank} {P Q : List Action} {L : List Center}
  {i k j : ℕ} {f : Observation}

theorem Runs.marks_eq (h : Runs v H P J L) : marks P = targets L := by
  induction h with
  | append _ _ ha hb =>
    simp only [marks,targets,List.map_append,List.filterMap_append] at *
    rw [ha,hb]
  | _ => rfl

theorem mem_marks (h : target P k = some i) : i ∈ marks P := by
  induction P generalizing k with
  | nil => cases h
  | cons a P ih =>
    rw [target] at h
    rw [marks,List.filterMap_cons]
    split at h
    · cases a with
      | route => cases h
      | center =>
        simp [marker] at h
        simp [marker,h]
    · have hi := ih h
      unfold marks at hi
      split <;> simp [hi]

theorem marker_eq {a : Action} (h : marker a k = some i) : k = 2 ∧ marker a 2 = some i := by
  cases a <;> simp [marker] at h ⊢
  exact h

theorem target_unique (hd : (marks P).Nodup) (hk : target P k = some i)
    (hj : target P j = some i) : k = j := by
  induction P generalizing k j with
  | nil => cases hk
  | cons a P ih =>
    rw [target] at hk hj
    rw [marks,List.filterMap_cons] at hd
    split at hk <;> split at hj
    · exact (marker_eq hk).1.trans (marker_eq hj).1.symm
    · rw [(marker_eq hk).2] at hd
      exact False.elim ((List.nodup_cons.mp hd).1 (mem_marks hj))
    · rw [(marker_eq hj).2] at hd
      exact False.elim ((List.nodup_cons.mp hd).1 (mem_marks hk))
    · have he : (marks P).Nodup := by
        split at hd
        · exact hd
        · exact (List.nodup_cons.mp hd).2
      have := ih he hk hj
      omega

variable (M : Networks) (z : Known)

theorem runs_marks : marks (script M z) = targets (Steps.run M z) :=
  (verified M z (v := fun _ => false) rfl).marks_eq

theorem public_target (k : ℕ) : target (script M z) k = some 0 ↔ k = 61 := by
  obtain ⟨U,V,hs,hu⟩ := public_offset M z
  have hp : target (script M z) 61 = some 0 := by
    rw [hs,target_append,ite_eq_right (by omega),show 61 - length U = 2 by omega]
    rfl
  exact ⟨fun h => target_unique (by rw [runs_marks]; exact unique M z) h hp,
    fun e => e.symm ▸ hp⟩

theorem command_slots (i : ℕ) :
    (∃! k, target (script M z) k = some i) ↔ i ≤ Tape.size M z := by
  constructor
  · rintro ⟨k,hk,_⟩
    have hi := mem_marks hk
    rw [runs_marks,covered] at hi
    exact hi
  · intro hi
    have hi' := (covered M z i).mpr hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi'
    obtain ⟨_,ht⟩ := (verified M z (v := fun _ => false) rfl).observe
    obtain ⟨k,_,hk,_⟩ := ht.spot hc
    exact ⟨k,hk,fun _ h => target_unique (by rw [runs_marks]; exact unique M z) h hk⟩

theorem public_change (hv : v 0 = false)
    (ht : Trace v (start (cx M z)) (script M z) (start (cc M z)) (Steps.run M z) f) :
    changed f 61 ↔ ∃ s, change z.val s true false ∧
      Pairing.Net.bits v 0 (Tape.size M z) = publicTape M z s := by
  have ha := ht.classify 61
  rw [(public_target M z 61).mpr rfl] at ha
  obtain ⟨c,hc,he,hw⟩ := ha
  rw [(public_only M z c hc).mp he] at hw
  exact hw.trans (Steps.verified M z hv).2

def Observed (w : Name) := ∃ (v : Setting) (f : Observation),
    v 0 = false ∧ Pairing.Net.bits v 0 (Tape.size M z) = w ∧
    Trace v (start (cx M z)) (script M z) (start (cc M z)) (Steps.run M z) f ∧
    ∃ k, target (script M z) k = some 0 ∧ changed f k

theorem observed_iff (w : Name) : Observed M z w ↔ Accepted M z w := by
  constructor
  · rintro ⟨v,f,hv,hw,ht,k,hk,hc⟩
    obtain rfl := (public_target M z k).mp hk
    have hs := (public_change M z hv ht).mp hc
    exact ⟨v,hv,hw,cv M z,by simp [Steps.run],rfl,(Steps.verified M z hv).2.mpr hs⟩
  · rintro ⟨v,hv,hw,c,hc,he,hp⟩
    rw [(public_only M z c hc).mp he] at hp
    obtain ⟨f,ht⟩ := (verified M z hv).observe
    exact ⟨v,f,hv,hw,ht,61,(public_target M z 61).mpr rfl,
      (public_change M z hv ht).mpr ((Steps.verified M z hv).2.mp hp)⟩

def OtherTrace (w : Name) := Observed M z w ∧ w ≠ publicTape M z (knownKey z)

theorem search_eq : OtherTrace M = Another M := by
  funext a w
  apply propext
  rw [OtherTrace,observed_iff,Another]

end SmithOdd.Short.Visits
