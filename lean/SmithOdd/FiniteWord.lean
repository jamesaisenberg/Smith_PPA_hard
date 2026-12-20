module
public import SmithOdd.Command

/-! Convert a word of natural-number instructions to the exact finite
interface of the physical exit theorem. No assertion about the numbering
of contacts outside the declared interval is needed. -/

@[expose] public section
namespace SmithOdd.Pairing
open Network Tape Function

variable {n : ℕ} [NeZero n] {W A B : Wiring}

def pin (n : ℕ) [NeZero n] (u : ℕ) : Fin n := Fin.ofNat n u

theorem pin_val {u : ℕ} (hu : u < n) : (pin n u).val = u := Nat.mod_eq_of_lt hu

def pins (n : ℕ) [NeZero n] (W : Wiring) := rename (pin n) W

theorem Matches.perfect (h : Matches n W) : Perfect (pins n W) := by
  unfold Perfect pins
  rw [rename_ends]
  apply (List.Perm.map _ h).trans
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro i
    exact iff_of_true (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,
      Fin.ext (pin_val i.isLt)⟩) (by simp)
  · apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    have e := congrArg Fin.val hij
    rwa [pin_val (List.mem_range.mp hi),pin_val (List.mem_range.mp hj)] at e

theorem Passes.joined (h : Passes n A B) : Joined (pins n A ++ pins n B) := by
  intro f hf i j
  simp only [pins,respects_append,rename_respects] at hf
  have he (z : Fin n) : f z = f (pin n 0) := by
    have hz := h _ hf.1 hf.2 z z.isLt
    simpa only [comp_apply,show pin n z.val = z from Fin.ext (pin_val z.isLt)] using hz
  exact (he i).trans (he j).symm

theorem respects_congr {V : Type} {E : Wires V} {f g : Color V}
    (h : ∀ u ∈ ends E, f u = g u) : Respects E f ↔ Respects E g := by
  unfold Respects
  apply forall_congr'; intro e; apply forall_congr'; intro he
  rw [h e.1 (List.mem_flatMap.mpr ⟨e,he,by simp⟩),h e.2 (List.mem_flatMap.mpr ⟨e,he,by simp⟩)]

theorem lift_change {u : ℕ} (h : Matches n A) (hu : u < n) (hc : Change 0 u A B) :
    Change (pin n 0) (pin n u) (pins n A) (pins n B) := by
  have h0 : 0 < n := NeZero.pos _
  have aux (f : Color (Fin n)) (q : Bool) :
      Respects (pins n A) (tie (pin n 0) (pin n u) f q) ↔
      Respects A (tie 0 u (f ∘ pin n) q) := by
    rw [pins,rename_respects]
    apply respects_congr
    intro i hi
    have he (j : ℕ) (hj : j < n) : pin n i = pin n j ↔ i = j :=
      ⟨fun e => by
        have hh := congrArg Fin.val e
        rwa [pin_val (h.mem.mp hi),pin_val hj] at hh,congrArg _⟩
    simp [tie,update_apply,he u hu,he 0 h0]
  refine ⟨fun e => hc.ne ?_,?_,?_⟩
  · have hh := congrArg Fin.val e
    rwa [pin_val h0,pin_val hu] at hh
  · intro f; simp only [aux]; rw [pins,rename_respects,hc.move]; rfl
  · intro f q c hf hr
    exact hc.anchor (f ∘ pin n) q c (fun i => hf _) ((aux f q).mp hr)

omit [NeZero n] in
theorem target_bound {u : ℕ} (h : Matches n B) (hc : Change 0 u A B) : u < n := by
  by_contra hn
  let f : Color ℕ := fun i => decide (i = u)
  have ht : ∀ i ∈ ends B, f i = false := by
    intro i hi
    have := h.mem.mp hi
    simp [f,show i ≠ u by omega]
  have hr : Respects B f := by
    intro e he
    exact (ht e.1 (List.mem_flatMap.mpr ⟨e,he,by simp⟩)).trans
      (ht e.2 (List.mem_flatMap.mpr ⟨e,he,by simp⟩)).symm
  have he := ((hc.move f).mp hr).1
  simp [f,hc.ne] at he

variable {cmds : Wiring} {first last : Wire}

def stages (n : ℕ) [NeZero n] (W : Wiring) (first : Wire) (cmds : Wiring)
    (i : ℕ) := pins n (stateAt (step W first) cmds i)

def finalState (W : Wiring) (first : Wire) (cmds : Wiring) (last : Wire) :=
  step (cmds.foldl step (step W first)) last

theorem finite_program (hw : Matches n W) (hl : legalWord W (first :: (cmds ++ [last])) = true)
    (hx : last.1 = partner 0 W) :
    Program (pin n 0) (pin n (partner 0 W)) (pin n ∘ target cmds)
      cmds.length (stages n W first cmds) (pins n W) (pins n (finalState W first cmds last)) ∧
    Perfect (stages n W first cmds 0) := by
  have w := program hw hl hx
  have hh := (trace_spec hw hl).1 (cmds.length + 2)
  have hfin : Matches n (finalState W first cmds last) := by
    have hlen : cmds.length + 2 = (first :: (cmds ++ [last])).length := by simp
    rw [hlen,stateAt,List.take_length,List.foldl_cons,List.foldl_append] at hh
    exact hh
  rw [legalWord,legal_append,Bool.and_eq_true,Bool.and_eq_true] at hl
  obtain ⟨a,b⟩ := first
  have hm := (trace_spec (legal_step hw hl.1).1 hl.2.1).1
  refine ⟨⟨lift_change (hm 0) (target_bound hw w.first) w.first,?_,
    lift_change (hm _) (target_bound hfin w.last) w.last⟩,(hm 0).perfect⟩
  intro i hi
  exact lift_change (hm i) (target_bound (hm (i+1)) (w.middle i hi)) (w.middle i hi)

def compiled (n : ℕ) [NeZero n] (W : Wiring) (first : Wire) (cmds E : Wiring) :=
  exterior (pin n 0) (pin n (partner 0 W)) (pin n ∘ target cmds)
    (stages n W first cmds) cmds.length (pins n E)

def displayed (W : Wiring) (first : Wire) (cmds : Wiring) (last : Wire) (k : ℕ) :=
  atRow (stateAt (step W first) cmds) W (finalState W first cmds last) cmds.length k

theorem finite_exit {E : Wiring} {k : ℕ} (hw : Matches n W)
    (hl : legalWord W (first :: (cmds ++ [last])) = true) (hx : last.1 = partner 0 W)
    (he : Matches n E) (hk : k ≤ cmds.length+2) :
    Ring.Physical (2*cmds.length+6) (2*k+1) (atLeg cmds.length)
      (compiled n W first cmds E) ↔
      ¬ (Joined (pins n (displayed W first cmds last k) ++ pins n E) ↔
         Joined (pins n (displayed W first cmds last (k+1)) ++ pins n E)) := by
  obtain ⟨w,hp⟩ := finite_program hw hl hx
  rw [compiled,w.physical_iff hp he.perfect hk]
  unfold displayed atRow stages
  split_ifs <;> rfl

end SmithOdd.Pairing
