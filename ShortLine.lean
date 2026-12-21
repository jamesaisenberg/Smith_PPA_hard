module

public import ShortExecution
public import SmithOdd.HubMarkers

@[expose] public section

/-! Instantiate the generic line-visit theorem with the 26-contact template
at every dense address. The data matching is explicit. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Network
open SelectorBlock.Interval (far data_ends)
open _root_.SmithOdd.Tape (rename)

variable (M : Networks) (z : Known)
def span := 4 + 26 * (table M z).length

def resolve (i : ℕ) : Sel :=
  (blocks M z).getD (addr M z i) (beginX M z)

def localData (v : Setting) (b : Sel) :=
  Fast.data (Block.read v b.1) (Block.read v b.2.1) (Block.read v b.2.2.1)
    (Block.read v b.2.2.2)

def chunk (v : Setting) (i : ℕ) : Wiring :=
  rename (far (left M z i) 26) (localData v (resolve M z i))

def data (v : Setting) : Wiring :=
  [(1,2),(span M z - 1,0)] ++ ((table M z).map Prod.fst).flatMap (chunk M z v)

variable {M z} {i k : ℕ}

theorem addr_bound (hi : domain M z i) : addr M z i < (table M z).length :=
  (List.idxOf_lt_length_iff.mpr hi).trans_eq (List.length_map ..)

theorem index_of (hk : k < (table M z).length) :
    ∃ i, domain M z i ∧ addr M z i = k := by
  have hl : k < ((table M z).map Prod.fst).length := by rwa [List.length_map]
  exact ⟨_,List.getElem_mem hl,(table_keys M z).idxOf_getElem k hl⟩

theorem left_pos (M : Networks) (z : Known) (i : ℕ) : 1 < left M z i := by
  unfold left
  omega

theorem right_bound (hi : domain M z i) : right M z i ≤ span M z - 2 := by
  have := addr_bound hi
  unfold right left span
  omega

theorem resolve_eq (n : Node) (hn : n ∈ table M z) : resolve M z n.1 = n.2 := by
  rw [resolve,←table_eq,List.getD_eq_getElem?_getD,List.getElem?_map,addr_lookup M z n hn]; rfl

theorem localData_matches (v : Setting) (b : Sel) : Matches 26 (localData v b) :=
  matching_sound (Fast.centers ..).1

theorem line (M : Networks) (z : Known) (v : Setting) :
    Line (span M z) (domain M z) (address M z) (chunk M z v) := by
  refine ⟨by unfold span; omega,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨left_pos ..,Nat.lt_add_of_pos_right (by decide : 0 < 26),right_bound hi⟩
  · intro x hx hn
    unfold span at hn
    obtain ⟨i,hi,he⟩ := index_of (M := M) (z := z) (k := (x-2)/26) (by omega)
    refine ⟨i,hi,?_⟩
    simp only [address,right,left,he]
    omega
  · intro i hi
    by_cases hz : addr M z i = 0
    · exact .inl (by simp [address,left,hz])
    have := addr_bound hi
    obtain ⟨j,hj,he⟩ := index_of (M := M) (z := z) (k := addr M z i - 1) (by omega)
    exact .inr ⟨j,hj,by simp only [address,right,left,he]; omega⟩
  · by_cases hz : (table M z).length = 0
    · exact .inl (by simp [span,hz])
    obtain ⟨j,hj,he⟩ := index_of (M := M) (z := z) (k := (table M z).length-1) (by omega)
    exact .inr ⟨j,hj,by simp only [address,right,left,he,span]; omega⟩
  · intro i j hi hj hne
    exact separated M z hne hi hj
  · intro i _
    exact data_ends (localData_matches v (resolve M z i)) (by decide) _

theorem supplies (M : Networks) (z : Known) (v : Setting) :
    Supplies (span M z) (domain M z) (chunk M z v) (data M z v) := by
  intro f
  simp only [data,List.cons_append,List.nil_append,List.forall_mem_cons,Respects,
    List.forall_mem_flatMap,domain]

theorem physical_tests (M : Networks) (z : Known) (v : Setting) :
    tests M z v (judge (address M z) (chunk M z v)) := by
  intro n hn W hw
  rw [judge,chunk,resolve_eq n hn]
  exact Fast.passes (left_pos M z n.1) hw _ _ _ _

theorem realizes (M : Networks) (z : Known) (v : Setting) :
    Realizes (span M z) (domain M z) (address M z) (judge (address M z) (chunk M z v))
      (fun W => Passes (span M z) W (data M z v)) := by
  have he : (fun W => Passes (span M z) W (data M z v)) =
      acceptsLine (span M z) (domain M z) (chunk M z v) :=
    funext fun _ => propext (Schedule.accepts_iff (supplies M z v))
  rw [he]
  exact (line M z v).realizes

theorem global_trace {v : Setting} {s : Schedule.Bank} {W : Wiring}
    (hv : v 0 = false) (hs : reflects M z (initial M z) s)
    (hw : Ready (span M z) (domain M z) (address M z) s W) :
    legalWord W (compile W (framed M z)) = true ∧
    Trace v (start (cx M z)) (script M z) (start (cc M z)) (Steps.run M z)
      (fun k => Passes (span M z) (stateAt W (compile W (framed M z)) k) (data M z v)) := by
  obtain ⟨hr,ht⟩ := execute (realizes M z v) (physical_tests M z v) (initial_table M z)
    hs hw (occupancy M z) (erase M z) (active_initial M z) (Visits.verified M z hv)
  rw [←expand_eq]
  exact ⟨hr.legal,ht⟩

end SmithOdd.Short.Slots
