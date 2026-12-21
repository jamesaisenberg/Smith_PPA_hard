import PatchCost
/-! Regroup the data matching by the logical bit it reads. This is a
permutation of wires and so preserves multiplicities as well as colors. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape
open _root_.SmithOdd.Tape (rename rename_ends)
open Pairing.Schedule.Grid (signal_ends)

def group (s : Read) := List.range' s.1 6
def cells (A : List Read) := A.flatMap group
def raw (v : Schedule.Setting) (s : Read) := signal s.1 (Block.read v s.2)

theorem far_signal {a : ℕ} (ha : 0 < a) (x : ℕ) (b : Bool) :
    rename (SelectorBlock.Interval.far x 26) (signal a b) = signal (x+a) b := by
  cases b <;> simp [signal,rename,SelectorBlock.Interval.far,ha.ne',Nat.add_assoc]

theorem raw_eq (x : ℕ) (b : Sel) (v : Schedule.Setting) :
    rename (SelectorBlock.Interval.far x 26) (Slots.localData v b) =
      (x+26,x+25) :: (four x b).flatMap (raw v) := by
  have app (A B : Pairing.Wiring) : rename (SelectorBlock.Interval.far x 26) (A++B) =
      rename (SelectorBlock.Interval.far x 26) A ++ rename (SelectorBlock.Interval.far x 26) B :=
    List.map_append
  simp only [Slots.localData,Fast.data,app,far_signal (by decide : 0 < 1),
    far_signal (by decide : 0 < 7),far_signal (by decide : 0 < 13),far_signal (by decide : 0 < 19),
    List.append_assoc,four,List.flatMap_cons,List.flatMap_nil,List.append_nil,raw]
  rfl

theorem regroup (A : List Read) (I : List ℕ) (hd : I.Nodup)
    (h : ∀ s ∈ A, s.2.1 ∈ I) :
    (I.flatMap (select A)).Perm A := by
  induction A with
  | nil => simp [select]
  | cons s A ih =>
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hx : ∀ i, select (s :: A) i = select [s] i ++ select A i := fun i => by
      rw [show s :: A = [s] ++ A from rfl,select,List.filter_append]; rfl
    have hs : I.flatMap (select [s]) = [s] := by
      obtain ⟨P,Q,he⟩ := List.mem_iff_append.mp (h s List.mem_cons_self)
      rw [he] at hd ⊢
      have hp := List.nodup_append.mp hd
      have h0 (L : List ℕ) (hn : s.2.1 ∉ L) : L.flatMap (select [s]) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro i hi
        simp [select,show s.2.1 ≠ i from fun he => hn (he.symm ▸ hi)]
      rw [List.flatMap_append,List.flatMap_cons,h0 _ (fun h => hp.2.2 _ h _ List.mem_cons_self rfl),
        h0 _ (List.nodup_cons.mp hp.2.1).1]
      simp [select]
    rw [show select (s :: A) = _ from funext hx]
    exact (List.flatMap_append_perm ..).symm.trans (by rw [hs]; exact .cons _ hh)

variable (M : Networks) (z : Known)
theorem by_block (v : Schedule.Setting) :
    (Slots.data M z v).Perm (spacers M z ++ (allReads M z).flatMap (raw v)) := by
  rw [Slots.data,spacers,List.append_assoc]
  apply List.Perm.append_left
  have hh (i : ℕ) : Slots.chunk M z v i = [pad M z i] ++ (atKey M z i).flatMap (raw v) :=
    raw_eq ..
  rw [allReads,List.flatMap_assoc]
  have he : (keys M z).map (pad M z) = (keys M z).flatMap (fun i => [pad M z i]) := by
    induction keys M z <;> simp_all only [List.map_nil,List.flatMap_nil,List.map_cons,List.flatMap_cons,List.singleton_append]
  rw [he]
  exact (List.Perm.flatMap_left (keys M z) (fun i _ => List.Perm.of_eq (hh i))).trans
    (List.flatMap_append_perm ..).symm

theorem by_channel (v : Schedule.Setting) :
    (Slots.data M z v).Perm (spacers M z ++ ((0 :: ids M z).flatMap
      (fun i => (channel M z i).flatMap (raw v)))) := by
  have hn : (0 :: ids M z).Nodup :=
    List.nodup_cons.mpr ⟨by simp [id_iff],List.nodup_range'⟩
  have hh := (regroup _ _ hn (fun _ => reads_listed M z)).flatMap_right (raw v)
  rw [List.flatMap_assoc] at hh
  exact (by_block M z v).trans (hh.symm.append_left _)

theorem ends_raw (A : List Read) (v : Schedule.Setting) :
    (ends (A.flatMap (raw v))).Perm (cells A) := by
  rw [ends,List.flatMap_assoc]
  exact List.Perm.flatMap_left A (fun s _ => signal_ends _ _)

theorem ranges : (ends (spacers M z) ++ cells (channel M z 0) ++
    (ids M z).flatMap (fun i => cells (channel M z i))).Perm (List.range (Slots.span M z)) := by
  let v : Schedule.Setting := fun _ => false
  have hh := ((by_channel M z v).symm.flatMap_right (fun e : ℕ × ℕ => [e.1,e.2])).trans
    (Slots.data_matches M z v)
  change (ends (spacers M z ++ _) ).Perm _ at hh
  rw [ends_append] at hh
  have hf := List.Perm.flatMap_left (0 :: ids M z) (fun i _ => ends_raw (channel M z i) v)
  rw [List.append_assoc]
  exact (hf.symm.append_left _).trans (by rw [ends_flat] at hh; exact hh)

theorem ground_ranges :
    (ends (ground M z)).Perm
      ((ends (spacers M z) ++ cells (channel M z 0)).map (dataSide M z)) := by
  rw [ground,rename_ends,ends_append]
  apply List.Perm.map
  apply List.Perm.append_left
  unfold ends
  rw [List.flatMap_assoc]
  exact List.Perm.flatMap_left _ (fun s _ => signal_ends _ _)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.by_channel
#print axioms SmithOdd.Short.Geometry.ranges
