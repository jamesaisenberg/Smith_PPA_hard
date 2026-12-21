module

public import ShortDelta

@[expose] public section

/-! Interpret each occupied slot by the corresponding relocated matching. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Function
open SelectorBlock.Interval (shift inj)
open _root_.SmithOdd.Tape (rename)
variable (M : Networks) (z : Known)

def domain (i : ℕ) := i ∈ (table M z).map Prod.fst
def address (i : ℕ) : Wire := (left M z i,right M z i)
def place (i : ℕ) (W : Wiring) := rename (shift (left M z i)) W
def physical (j : Job) : Schedule.Job := (j.1,place M z j.1 (localWord j.2))
def expand (p : List Job) := batch (address M z) (p.map (physical M z))

def reflects (H : State) (s : Schedule.Bank) :=
  ∀ c ∈ H, s c.1.1 = place M z c.1.1 (localState c.2)

def tests (v : Setting) (F : Judge) :=
  ∀ n ∈ table M z, ∀ W, Matches 26 W → (F n.1 (place M z n.1 W) ↔ seen v n.2 W)

variable {M z} {H J U : State} {s : Schedule.Bank} {i : ℕ} {b : Sel} {d : Option Bool}
  {a : Action} {p : List Job}

theorem expand_eq : expand M z (program M z) = framed M z := by
  simp only [expand,batch,framed,indexed,List.flatMap_map]; rfl

theorem expand_length (M : Networks) (z : Known) (p : List Job) :
    (expand M z p).length = Visits.length (p.map Prod.snd) := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    have hh : expand M z (j::p) = emit (left M z j.1) j.2 ++ expand M z p := rfl
    rw [hh,List.length_append,emit_length,ih,List.map_cons,length_cons]

theorem expand_append (M : Networks) (z : Known) (p q : List Job) :
    expand M z (p++q) = expand M z p ++ expand M z q := by
  rw [expand,List.map_append,batch_append]; rfl

theorem labels_ok (hn : nodes H = ↑(table M z)) : (labels H).Nodup := by
  rw [labels,hn,Multiset.map_coe,Multiset.coe_nodup]
  exact table_keys M z

theorem occupied (hn : nodes H = ↑(table M z)) (c : Cell) (hc : c ∈ H) :
    c.1 ∈ table M z := by
  have ht : c.1 ∈ nodes H := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
  rwa [hn,Multiset.mem_coe] at ht

theorem exists_cell (hn : nodes H = ↑(table M z)) (hi : domain M z i) :
    ∃ c ∈ H, c.1.1 = i := by
  have he : i ∈ labels H := by
    rw [labels,hn,Multiset.map_coe,Multiset.mem_coe]
    exact hi
  obtain ⟨n,hm,rfl⟩ := Multiset.mem_map.mp he
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hm
  exact ⟨c,hc,rfl⟩

theorem absent (hn : nodes (row (i,b) d + U) = ↑(table M z)) (c : Cell) (hc : c ∈ U) :
    c.1.1 ≠ i := by
  have h := labels_ok hn
  rw [labels,nodes_add,nodes_row,Multiset.map_add,Multiset.map_singleton,
    Multiset.singleton_add,Multiset.nodup_cons] at h
  exact fun he => h.1 (Multiset.mem_map.mpr ⟨c.1,Multiset.mem_map.mpr ⟨c,hc,rfl⟩,he⟩)

theorem reflects.lookup (hs : reflects M z (row (i,b) d + U) s) :
    s i = place M z i (localState d) :=
  hs ((i,b),d) (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)))

theorem reflects.next (hs : reflects M z (row (i,b) d + U) s)
    (hn : nodes (row (i,b) d + U) = ↑(table M z)) (e : Option Bool) :
    reflects M z (row (i,b) e + U) (update s i (place M z i (localState e))) := by
  intro c hc
  rcases Multiset.mem_add.mp hc with hm|hm
  · obtain rfl := Multiset.mem_singleton.mp hm
    exact update_self ..
  · rw [update_of_ne (absent hn c hm)]
    exact hs c (Multiset.mem_add.mpr (.inr hm))

theorem placed (hs : reflects M z (row (i,selector a) (src a) + U) s) :
    Local s (physical M z (i,a)) (update s i (place M z i (localState (dst a)))) := by
  let f := shift (left M z i)
  have hf := inj (left M z i)
  have hz : f 0 = 0 := rfl
  have he := hs.lookup
  obtain ⟨hl,hm⟩ := word_ok a
  refine ⟨?_,?_,?_,fun _ hi => (update_of_ne hi _ _).symm⟩
  · simp only [physical,place] at *
    rw [he,rename_legalWord hf hz,hl]
  · simp only [physical,update_self,place]
    have hw := local_matches (dst a)
    exact (show Sparse _ from ⟨hw.nodup,hw.mem.mpr (by decide)⟩).rename_of hf hz
  · simp only [physical,update_self,place] at *
    rw [he,rename_fold hf hz]
    exact hm.rename_eq hf

end SmithOdd.Short.Slots
