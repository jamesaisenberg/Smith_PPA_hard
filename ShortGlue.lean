module

public import ShortLine

@[expose] public section

/-! A single interval cover proves the matching property for both parities.
The programmable blocks occupy half-open intervals beginning at each left
boundary. The passive matching uses the intervals shifted by one. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Network
open _root_.SmithOdd.Tape (rename rename_ends)
open SelectorBlock.Interval (shift far)
variable {M : Networks} {z : Known} {i y : ℕ} {W : Wiring}

theorem data_interval (p : ℕ) (hw : Matches 26 W) (y : ℕ) :
    y ∈ ends (rename (far p 26) W) ↔ p+1 ≤ y ∧ y < p+1+26 := by
  rw [(SelectorBlock.Interval.data_ends hw (by decide) p).mem_iff,List.mem_cons,mem_labels]
  unfold Inside
  omega

theorem local_interval (p : ℕ) (hw : Matches 26 W) (y : ℕ) :
    y ∈ ends (rename (localName p) (rename (shift p) W)) ↔ p ≤ y ∧ y < p+26 := by
  rw [rename_ends,List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [SelectorBlock.Interval.span hw (by decide)] at hu
    unfold Inside at hu
    unfold localName
    split <;> omega
  · rintro ⟨h₁,h₂⟩
    by_cases h : y = p
    · exact ⟨0,(SelectorBlock.Interval.span hw (by decide) ..).mpr (.inl rfl),by simp [localName,h]⟩
    · exact ⟨y,(SelectorBlock.Interval.span hw (by decide) ..).mpr (.inr ⟨by omega,h₂⟩),
        by unfold localName; split <;> omega⟩

def pool (M : Networks) (z : Known) (f : ℕ → Wiring) :=
  ((table M z).map Prod.fst).flatMap f

theorem interval_union {r : ℕ} {f : ℕ → Wiring}
    (h : ∀ i, domain M z i → ∀ y, y ∈ ends (f i) ↔
      left M z i + r ≤ y ∧ y < left M z i + r + 26) (y : ℕ) :
    y ∈ ends (pool M z f) ↔ 2+r ≤ y ∧ y < span M z - 2 + r := by
  have he : ends (pool M z f) = ((table M z).map Prod.fst).flatMap (fun i => ends (f i)) := by
    simp only [ends,pool,List.flatMap_assoc]
  rw [he,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hy⟩
    have hx := (h i hi y).mp hy
    have hb := right_bound (M := M) (z := z) hi
    unfold right at hb
    have := left_pos M z i
    omega
  · rintro ⟨h₀,h₁⟩
    unfold span at h₁
    obtain ⟨i,hi,he⟩ := index_of (M := M) (z := z) (k := (y-2-r)/26) (by omega)
    exact ⟨i,hi,(h i hi y).mpr (by unfold left; omega)⟩

theorem interval_distinct {r : ℕ} {f : ℕ → Wiring}
    (h : ∀ i, domain M z i → ∀ y, y ∈ ends (f i) ↔
      left M z i + r ≤ y ∧ y < left M z i + r + 26)
    (hn : ∀ i, domain M z i → (ends (f i)).Nodup) : (ends (pool M z f)).Nodup := by
  have he : ends (pool M z f) = ((table M z).map Prod.fst).flatMap (fun i => ends (f i)) := by
    simp only [ends,pool,List.flatMap_assoc]
  rw [he]
  refine List.nodup_flatMap.mpr ⟨hn,?_⟩
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (table_keys M z))
  intro i j hi hj hne
  refine List.disjoint_left.mpr ?_
  intro x hx hy
  have hh := separated M z hne hi hj
  unfold right at hh
  rw [h i hi] at hx
  rw [h j hj] at hy
  omega

theorem data_matches (M : Networks) (z : Known) (v : Setting) :
    Matches (span M z) (data M z v) := by
  have hd (i : ℕ) (_ : domain M z i) := data_interval (left M z i)
    (localData_matches v (resolve M z i))
  have hn (i : ℕ) (_ : domain M z i) : (ends (chunk M z v i)).Nodup :=
    (SelectorBlock.Interval.data_ends (localData_matches v (resolve M z i)) (by decide) _).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨by simp [Inside],List.nodup_range.filter _⟩)
  have hp := interval_union (M := M) (z := z) (r := 1) (f := chunk M z v) hd
  have hh := interval_distinct (M := M) (z := z) (r := 1) (f := chunk M z v) hd hn
  have hw : 4 ≤ span M z := by unfold span; omega
  change (1 :: 2 :: (span M z-1) :: 0 :: ends (pool M z (chunk M z v))).Perm _
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro x
    simp only [List.mem_cons,hp,List.mem_range]
    omega
  · simp only [List.nodup_cons,List.mem_cons,hp,hh]
    exact ⟨by omega,by omega,by omega,by omega,trivial⟩

end SmithOdd.Short.Slots
