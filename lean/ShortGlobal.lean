import ShortStart

/-! Complete static selector wiring and the compiled trace for each setting.
The initial active slot list consists of the x choice, the left check, the
left circuit main selectors and the zero selectors on the forward leg. -/
namespace SmithOdd.Short.Slots
open Undirected Short.Tape Pairing Pairing.Schedule Steps Visits Network
open Pairing.Net (Gate names)

variable (M : Networks) (z : Known)

def cells (b : Gate → Node) (s : Option Bool) (Q : List Gate) :=
  Q.map fun g => (b g,s)

def initList : List Cell :=
  [(X M z,pre),(Y M z,off),(V M z,off),(L M z,on),(C M z,off)] ++
  cells writer off (F M z) ++ cells blanker on (F M z) ++
  cells writer off (G0 M z) ++ cells blanker off (G0 M z) ++
  cells writer on (LG M z) ++ cells blanker off (LG M z)

def keys (A : List Cell) := A.map (fun c => c.1.1)
def modesOf (A : List Cell) (i : ℕ) :=
  (A.map Prod.snd).getD ((keys A).idxOf i) none
def modes := modesOf (initList M z)

theorem mode_eq {A : List Cell} (hd : (keys A).Nodup) (c : Cell) (hc : c ∈ A) :
    modesOf A c.1.1 = c.2 := by
  unfold modesOf
  have hh : A[(keys A).idxOf c.1.1]? = some c := by
    have h := List.getElem?_idxOf (List.mem_map_of_mem (f := fun c : Cell => c.1.1) hc)
    rw [List.getElem?_map] at h
    obtain ⟨d,hm,he⟩ := Option.map_eq_some_iff.mp h
    exact hm.trans (congrArg some (List.inj_on_of_nodup_map hd
      (List.mem_of_getElem? hm) hc he))
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,hh]; rfl

theorem init_eq : (↑(initList M z) : State) = initial M z := by
  have hin (c : Cell) (L : List Cell) : (↑(c::L) : State) = {c} + ↑L := by
    rw [Multiset.singleton_add]; rfl
  simp only [initList,initial,reg,before,after,dormant,row,bank,cells,←Multiset.coe_add,
    hin,on,off]
  ac_rfl

theorem reflects_initial : reflects M z (initial M z) (stored M z (modes M z)) := by
  have hn := labels_ok (initial_table M z)
  rw [←init_eq,labels,nodes,Multiset.map_coe,Multiset.map_coe,List.map_map,
    Multiset.coe_nodup] at hn
  intro c hc
  rw [←init_eq,Multiset.mem_coe] at hc
  rw [stored,modes,mode_eq (A := initList M z) hn c hc]

def input := build M z (modes M z)
def commands := compile (input M z) (framed M z)

theorem count : (commands M z).length =
    39 * Tape.size M z + 95 * width z.val + 47 := framed_length M z _

theorem root_length : (commands M z).length = Visits.length (script M z) := by
  rw [count,length_script]

theorem span_size : span M z = 4 + 26 * (2 * Tape.size M z - 1) := by
  rw [←length_blocks,←table_eq,List.length_map]; rfl

/-- No graph-realization assumptions. The same initial matching and command
word work for every tape, including every noncanonical setting. -/
theorem root_trace {v : Setting} (hv : v 0 = false) :
    Matches (span M z) (input M z) ∧ legalWord (input M z) (commands M z) = true ∧
    Matches (span M z) (data M z v) ∧ (commands M z).length = Visits.length (script M z) ∧
    Trace v (start (cx M z)) (script M z) (start (cc M z)) (Steps.run M z)
      (fun k => Passes (span M z) (stateAt (input M z) (commands M z) k) (data M z v)) := by
  obtain ⟨hl,ht⟩ := global_trace hv (reflects_initial M z) (build_ready M z _)
  exact ⟨build_matches M z _,hl,data_matches M z v,root_length M z,ht⟩

end SmithOdd.Short.Slots
#print axioms SmithOdd.Short.Slots.root_trace
