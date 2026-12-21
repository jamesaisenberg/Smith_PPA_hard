import Writers

/-! Explicit inventory of the six-contact signals, including constants and
literal signs. Pull the unique writer occurrence out of each list and
place all remaining occurrences in the order of the return. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected Steps Visits Short.Tape
open Pairing.Block (Lit)
abbrev Read := ℕ × Lit
def four (x : ℕ) (b : Sel) : List Read :=
  [(x+1,b.2.1),(x+7,b.2.2.1),(x+13,b.1),(x+19,b.2.2.2)]
def select (A : List Read) (i : ℕ) := A.filter (fun s => s.2.1 == i)
def before (A : List Read) (x : ℕ) := A.filter (fun s => decide (s.1 < x))
def after (A : List Read) (x : ℕ) := A.filter (fun s => decide (x+26 < s.1))

variable (M : Networks) (z : Known)
def keys := (Slots.table M z).map Prod.fst
def atKey (j : ℕ) := four (Slots.left M z j) (Slots.resolve M z j)
def allReads := (keys M z).flatMap (atKey M z)
def channel (i : ℕ) := select (allReads M z) i
def headRead (i : ℕ) : Read := (offset M z i + 19,i,false)
def others (i : ℕ) := (before (channel M z i) (offset M z i)).reverse ++
    after (channel M z i) (offset M z i)

theorem slots_eq_reads : (allReads M z).map (fun s => s.2.1) = slots M z := by
  simp only [allReads,keys,slots,← Slots.table_eq,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro n hn
  rw [atKey,Slots.resolve_eq _ hn]
  rfl

theorem reads_listed {s : Read} (h : s ∈ allReads M z) : s.2.1 ∈ 0 :: ids M z := by
  have ht : s.2.1 ∈ slots M z := by rw [← slots_eq_reads]; exact List.mem_map_of_mem h
  by_cases hh : s.2.1 = 0
  · rw [hh]; exact .head _
  · exact List.mem_cons_of_mem _ ((id_iff M z _).mpr
      ⟨Nat.pos_of_ne_zero hh,slots_bound M z ht⟩)

theorem channel_len {i : ℕ} (hi : i ∈ ids M z) :
    (channel M z i).length = occurrences M z i := by
  have h0 := ((id_iff M z i).mp hi).1.ne'
  rw [occurrences,reads,List.count_filter (by simp [h0]),← slots_eq_reads,
    List.count_eq_length_filter,List.filter_map,List.length_map]
  rfl

theorem atKey_bound {j : ℕ} {s : Read} (h : s ∈ atKey M z j) :
    Slots.left M z j < s.1 ∧ s.1 < Slots.right M z j := by
  simp only [atKey,four,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [Slots.right]

theorem home_list {i : ℕ} (hi : i ∈ ids M z) :
    select (atKey M z (owner M z i)) i = [headRead M z i] := by
  obtain ⟨he,ha,ht,hx,_⟩ := resolved M z hi
  simp [select,atKey,four,he,ha,ht,hx,headRead,offset]

def middleReads (A : List Read) (x : ℕ) :=
  A.filter (fun s => !decide (s.1 < x) && !decide (x+26 < s.1))

theorem mid_eq {i : ℕ} (hi : i ∈ ids M z) :
    middleReads (channel M z i) (offset M z i) = [headRead M z i] := by
  let x := offset M z i
  let block (j : ℕ) := middleReads (select (atKey M z j) i) x
  have hz (A : List ℕ) (hs : A ⊆ keys M z) (hn : owner M z i ∉ A) : A.flatMap block = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    apply List.filter_eq_nil_iff.mpr
    intro s ht
    obtain ⟨hl,hr⟩ := atKey_bound M z (List.mem_filter.mp ht).1
    have hu : j ≠ owner M z i := fun h => hn (h ▸ hj)
    have hh := Slots.separated M z hu (hs hj) (owner_domain M z hi)
    unfold Slots.right at hr hh
    unfold x offset
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  have ho : owner M z i ∈ keys M z := owner_domain M z hi
  obtain ⟨A,B,he⟩ := List.mem_iff_append.mp ho
  have hn : (keys M z).Nodup := Slots.table_keys M z
  rw [he] at hn
  obtain ⟨_,hh,hb⟩ := List.nodup_append.mp hn
  have ha : A ⊆ keys M z := by rw [he]; exact List.subset_append_left _ _
  have hc : B ⊆ keys M z := by rw [he]; exact fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hh' : middleReads (channel M z i) x = (keys M z).flatMap block := by
    simp only [channel,select,allReads,middleReads,List.filter_flatMap,block]
  rw [hh',he,List.flatMap_append,List.flatMap_cons,
    hz A ha (fun h => hb _ h _ List.mem_cons_self rfl),hz B hc (List.nodup_cons.mp hh).1,
    List.nil_append,List.append_nil]
  unfold block
  rw [home_list M z hi]
  simp [middleReads,headRead,x]

theorem rotate_reads (A : List Read) (x : ℕ) :
    (middleReads A x ++ ((before A x).reverse ++ after A x)).Perm A := by
  let p := fun s : Read => decide (s.1 < x)
  let q := fun s : Read => decide (x+26 < s.1)
  have hh := List.filter_append_perm p A
  have hq := List.filter_append_perm q (A.filter (fun s => !p s))
  have he : (A.filter (fun s => !p s)).filter q = after A x := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    simp [p,q]
    omega
  have hm : (A.filter (fun s => !p s)).filter (fun s => !q s) = middleReads A x := by
    simp only [List.filter_filter,middleReads,p,q,Bool.and_comm]
  rw [he,hm] at hq
  exact (List.perm_append_comm_assoc ..).trans (((List.reverse_perm _).append
    (List.perm_append_comm.trans hq)).trans hh)

theorem ordered {i : ℕ} (hi : i ∈ ids M z) :
    (headRead M z i :: others M z i).Perm (channel M z i) := by
  have hh := rotate_reads (channel M z i) (offset M z i)
  rw [mid_eq M z hi] at hh
  exact hh

theorem extra_eq {i : ℕ} (hi : i ∈ ids M z) :
    (others M z i).length = extra M z i := by
  have hh := (ordered M z hi).length_eq
  rw [List.length_cons,channel_len M z hi] at hh
  unfold extra
  omega

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.ordered
#print axioms SmithOdd.Short.Geometry.extra_eq
