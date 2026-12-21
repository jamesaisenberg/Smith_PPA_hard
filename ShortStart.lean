module

public import ShortGlue

@[expose] public section

/-! Assemble an arbitrary list of slot states into a single matching on the
selector grid. No warm-up word is necessary. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Network
open _root_.SmithOdd.Tape (rename rename_ends)
open SelectorBlock.Interval (shift inj)

abbrev Modes := ℕ → Option Bool
variable (M : Networks) (z : Known) (m : Modes)
def stored (i : ℕ) := place M z i (localState (m i))
def piece (i : ℕ) := rename (localName (left M z i)) (stored M z m i)
def build := [(0,1),(span M z - 2,span M z - 1)] ++ pool M z (piece M z m)

theorem chunk_distinct (i : ℕ) : (ends (piece M z m i)).Nodup := by
  let a := left M z i
  have he : localName a ∘ shift a = (fun x => a+x) := by
    funext x
    simp only [Function.comp_apply,localName,shift]
    split_ifs <;> omega
  rw [piece,stored,place,rename_ends,rename_ends,List.map_map,he]
  exact (local_matches _).nodup.map (by intro x y h; exact Nat.add_left_cancel h)

theorem build_matches : Matches (span M z) (build M z m) := by
  have h (i : ℕ) (_ : domain M z i) := local_interval (left M z i) (local_matches (m i))
  have hp := interval_union (M := M) (z := z) (r := 0) (f := piece M z m) h
  have hh := interval_distinct (M := M) (z := z) (r := 0) (f := piece M z m) h
    (fun i _ => chunk_distinct M z m i)
  have hw : 4 ≤ span M z := by unfold span; omega
  change (0 :: 1 :: (span M z-2) :: (span M z-1) :: ends (pool M z (piece M z m))).Perm _
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro x
    simp only [List.mem_cons,hp,List.mem_range]
    omega
  · simp only [List.nodup_cons,List.mem_cons,hp,hh]
    exact ⟨by omega,by omega,by omega,by omega,trivial⟩

theorem region {i : ℕ} (hi : domain M z i) :
    Region (span M z) (left M z i) (right M z i) (stored M z m i) := by
  have h := right_bound hi
  have hl := left_pos M z i
  unfold right at h
  exact SelectorBlock.Interval.region (local_matches _) (by decide) hl (by omega)

theorem build_stores {i : ℕ} (hi : domain M z i) :
    Stores (build M z m) (left M z i) (stored M z m i) := by
  intro u hu
  have hm (e : Wire) (he : e ∈ stored M z m i) :
      (localName (left M z i) e.1,localName (left M z i) e.2) ∈ build M z m :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨e,he,rfl⟩⟩)
  apply partner_of_mem (build_matches M z m).nodup
  rcases partner_mem hu with h|h
  · exact .inl (hm _ h)
  · exact .inr (hm _ h)

theorem build_ready :
    Ready (span M z) (domain M z) (address M z) (stored M z m) (build M z m) := by
  have hh := build_matches M z m
  refine ⟨hh,partner_of_mem hh.nodup (.inl List.mem_cons_self),
    fun _ hi => region M z m hi,fun _ hi => build_stores M z m hi,?_⟩
  intro i j hi hj hij x hx hy
  have ha := (region M z m hi).occupy.mp hx
  have hb := (region M z m hj).occupy.mp hy
  have h := separated M z hij hi hj
  omega

end SmithOdd.Short.Slots
