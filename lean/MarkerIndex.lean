import SharedLayout

/-! Recover physical marker indices by a polynomial-time scan of the
encoded visits. The root positions in Board start at zero, one less
than the positions on the path starting at s. -/
namespace SmithOdd.Short.Geometry
open Undirected Pairing Steps Visits Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open SmithOdd.Short.Tape

def rowTags (q : Visits.Code) : List ℕ :=
  if q.2.1 then [0,0,q.2.2.1+1,0,0] else if q.2.2.2.1 then List.replicate 19 0
  else List.replicate 15 0

def tags (A : List Action) := (A.map Visits.code).flatMap rowTags

theorem row_length (a : Action) : (rowTags (Visits.code a)).length = cost a := by
  cases a with
  | route b d =>
    rcases b with ⟨b,w⟩
    simp only [route_cost,rowTags,Visits.code,Bool.false_eq_true,ite_false]
    cases w <;> rfl
  | center => rfl

theorem tags_length (A : List Action) : (tags A).length = Visits.length A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (rowTags (Visits.code a) ++ tags A).length = _
    rw [List.length_append,ih,row_length,length_cons]

private theorem row_lookup (a : Action) (k : ℕ) (hk : k < cost a) :
    (rowTags (Visits.code a))[k]? = some (((marker a k).map (·+1)).getD 0) := by
  cases a with
  | route b d =>
    rcases b with ⟨b,w⟩
    rw [route_cost] at hk
    cases w <;> simp only [rowTags,Visits.code,Visits.marker,Bool.false_eq_true,ite_false,ite_true,List.getElem?_replicate] at hk ⊢ <;> simp [hk]
  | center b i d =>
    rw [center_cost] at hk
    interval_cases k <;> rfl

theorem tag_lookup (A : List Action) (k i : ℕ) :
    (tags A)[k]? = some (i+1) ↔ Visits.target A k = some i := by
  induction A generalizing k with
  | nil => simp [tags,Visits.target]
  | cons a A ih =>
    change (rowTags (Visits.code a) ++ tags A)[k]? = some (i+1) ↔ _
    rw [Visits.target]
    split
    · rename_i hk
      rw [List.getElem?_append_left (by rwa [row_length]),row_lookup a k hk]
      cases marker a k <;> simp
    · rename_i hk
      rw [List.getElem?_append_right (by rw [row_length]; omega),row_length,ih]

variable (M : Networks) (z : Known)
def index (i : ℕ) := (tags (script M z)).idxOf (i+1)
def mark (i : ℕ) := 2 * index M z i + 1
def markers := (Net.window 0 (Tape.size M z)).map (mark M z)

theorem index_iff {i k : ℕ} (hi : i ≤ Tape.size M z) :
    index M z i = k ↔ Visits.target (script M z) k = some i := by
  obtain ⟨j,hj,hu⟩ := (command_slots M z i).mpr hi
  have hm := List.mem_of_getElem? ((tag_lookup _ _ _).mpr hj)
  have he : Visits.target (script M z) (index M z i) = some i :=
    (tag_lookup _ _ _).mp (List.getElem?_idxOf hm)
  exact ⟨fun h => h ▸ he, fun h => (hu _ he).trans (hu _ h).symm⟩

theorem index_lt {i : ℕ} (hi : i ≤ Tape.size M z) :
    index M z i < (Slots.commands M z).length := by
  rw [(Slots.root_trace M z (v := fun _ => false) rfl).2.2.2.1]
  exact Nat.lt_of_not_ge fun hn => (Option.some_ne_none i)
    (((index_iff M z hi).mp rfl).symm.trans (Visits.target_bound _ _ hn))

theorem mark_inj {i j : ℕ} (hi : i ≤ Tape.size M z) (hj : j ≤ Tape.size M z)
    (he : mark M z i = mark M z j) : i = j := by
  unfold mark at he
  exact Option.some.inj (((index_iff M z hi).mp
    (show index M z i = index M z j by omega)).symm.trans ((index_iff M z hj).mp rfl))

theorem mem_markers (x : ℕ) :
    x ∈ markers M z ↔ ∃ i, 0 < i ∧ i ≤ Tape.size M z ∧ mark M z i = x := by
  simp only [markers,List.mem_map,Net.window_mem,zero_add,and_assoc]

theorem markers_nd : (markers M z).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range'
  intro i hi j hj he
  exact mark_inj M z (by simpa using (Net.window_mem.mp hi).2)
    (by simpa using (Net.window_mem.mp hj).2) he

theorem free_iff (j : ℕ) :
    Visits.free (script M z) j ↔ j-1 ∉ markers M z := by
  rw [mem_markers]
  constructor
  · rintro hf ⟨i,hi,hb,he⟩
    unfold mark at he
    have := hf _ _ (by omega) ((index_iff M z hb).mp rfl)
    omega
  · intro hf k i he ht
    by_contra hn
    have hm := mem_marks ht
    rw [runs_marks,covered] at hm
    exact hf ⟨i,by omega,hm,by rw [mark,(index_iff M z hm).mpr ht]; omega⟩

theorem public_free : 123 ∉ markers M z := by
  apply (free_iff M z 124).mp
  intro k i he ht
  obtain rfl : k = 61 := by omega
  exact Option.some.inj (ht.symm.trans ((public_target M z _).mpr rfl))

theorem row_poly : ComputableInPolyTime rowTags encVisit Double.encTour := by
  have h := ComputableInPolyTime.id' (encIn := encVisit)
  have hi := h.snd'.snd'.fst'.binary_add' (.const 1)
  unfold rowTags
  apply ite_decide h.snd'.fst'
  · fun_prop
  · exact ite_decide h.snd'.snd'.snd'.fst' (.const _) (.const _)

theorem tags_poly : ComputableInPolyTime (fun a => tags (script M a)) encKnown Double.encTour :=
  flatMapWithInput (script_poly M) (row_poly.comp (.snd _ _))

theorem mark_poly : _root_.SmithOdd.Tape.Names encKnown (mark M) := by
  have hi := (ComputableInPolyTime.snd encKnown encNat).binary_add' (.const 1)
  have hx := unary_to_binary.comp (idxOfWithInput ((tags_poly M).comp (.fst _ _)) hi)
  exact ((ComputableInPolyTime.const 2).binary_mul' hx).binary_add' (.const 1)

theorem markers_poly : ComputableInPolyTime (markers M) encKnown Double.encTour := by
  have hr := ComputableInPolyTime.range.comp (size_poly M)
  have hw : ComputableInPolyTime (fun a => Net.window 0 (Tape.size M a)) encKnown Double.encTour := by
    have he (n : ℕ) : Net.window 0 n = (List.range n).map (fun i => 1+i) := by
      simp [Net.window,List.range'_eq_map_range]
    simp_rw [he]
    exact (ComputableInPolyTime.map ((ComputableInPolyTime.const 1).binary_add'
      unary_to_binary)).comp hr
  exact mapWithInput hw (mark_poly M)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.markers_poly
