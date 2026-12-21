import ReadOrder
/-! The fixed bridges, before degree-two suppression. The two splits
in X and the straight continuation are performed on the data side of
the program. A cut at that socket in the program never changes them. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected Steps Visits Short.Tape
open _root_.SmithOdd.Tape (rename)

def six (d : ℕ) (flip neg : Bool) :=
  let p := if neg then [0,3,4,1,2,5] else [0,1,2,3,4,5]
  p.map (fun i => d + (if flip then 5-i else i))

def order6 (x : ℕ) (s : Read) := six s.1 (decide (x < s.1)) s.2.2

def cables (x : ℕ) (B : List Read) := B.flatMap (order6 x)

def dataPin (Y : ℕ) (k : ℕ) :=
  if k = 30 then terminal Y 8 else if k = 32 then terminal Y 10
    else if k = 34 then terminal Y 12 else contact k

def plugs (Y : ℕ) :=
  [(terminal Y 9,contact 30),(terminal Y 11,contact 32),(terminal Y 13,contact 34)]

def ctl (I : ℕ) (shared value : Bool) : Pairing.Wiring :=
  if shared then plugs I else rename (terminal I) (signal 7 value)

def focus (I : ℕ) (shared : Bool) :=
  [terminal I 2,terminal I 3,terminal I 4,terminal I 5,terminal I 6,
   terminal I (if shared then 7 else 13)]

def tie (Y I x : ℕ) (shared value : Bool) :=
  ctl I shared value ++ (focus I shared).zip ((six (x+19) false true).map (dataPin Y))

def more (Y I x : ℕ) (B : List Read) :=
  ((List.range' 14 (6*B.length)).map (terminal I)).zip ((cables x B).map (dataPin Y))

def fixedData (s : Read) := signal s.1 s.2.2

variable (M : Networks) (z : Known)
def borrow := mark M z (y M z)
def dataSide := dataPin (borrow M z)
def pad (j : ℕ) := (Slots.right M z j,Slots.left M z j+25)
def spacers := [(1,2),(Slots.span M z-1,0)] ++ (keys M z).map (pad M z)
def ground := rename (dataSide M z) (spacers M z ++ (channel M z 0).flatMap fixedData)

def lead (i : ℕ) := ((board M z).pos 0 (mark M z i),terminal (mark M z i) 1)
def ties (i : ℕ) :=
  tie (borrow M z) (mark M z i) (offset M z i) (decide (i = y M z)) (fixedBit M z i)
def extensions (i : ℕ) :=
  more (borrow M z) (mark M z i) (offset M z i) (others M z i)
def harness (i : ℕ) := lead M z i :: (ties M z i ++ extensions M z i)
def bridges := ground M z ++ (ids M z).flatMap (harness M z)

theorem six_perm (d : ℕ) (r s : Bool) : (six d r s).Perm (List.range' d 6) := by
  have ht : ∀ r s, (six 0 r s).Perm (List.range 6) := by decide +kernel
  have he : six d r s = (six 0 r s).map (d+·) := by
    simp [six,List.map_map,Function.comp_def]
  rw [he,List.range'_eq_map_range]
  exact (ht r s).map _

theorem six_len (d : ℕ) (r s : Bool) : (six d r s).length = 6 :=
  (six_perm d r s).length_eq.trans List.length_range'

theorem len_cables (x : ℕ) (B : List Read) : (cables x B).length = 6*B.length := by
  simp [cables,List.length_flatMap,order6,six_len,Nat.mul_comm]

theorem lead_color (t : Color ℕ) (h : Respects (bridges M z) t) :
    ∀ i ∈ markers M z, t ((board M z).pos 0 i) = palette t i 1 := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := (marker_iff M z i).mp hi
  exact h (lead M z j) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hj,List.mem_cons_self⟩))

theorem y_id : y M z ∈ ids M z := (split_ids M z _).mpr (.inr (.inr (.inl rfl)))
theorem y_pin : borrow M z ∈ markers M z := mark_mem M z (y_id M z)

theorem extra_width {i : ℕ} (hi : i ∈ ids M z) :
    (chain M z (mark M z i)).ring.r = 14+6*(others M z i).length := by
  rw [chain,child_mark M z hi,(CompactChain.layout _).1,extra_eq M z hi]

theorem pins_from {i : ℕ} (hi : i ∈ ids M z) :
    positive (chain M z (mark M z i)).ring.r =
    List.range' 1 13 ++ List.range' 14 (6*(others M z i).length) := by
  rw [extra_width M z hi,positive,List.range_add,List.range'_eq_map_range
    (s := 14) (n := 6*(others M z i).length)]
  rfl

theorem groups_eq {i : ℕ} (hi : i ∈ ids M z) (b : Bool) :
    signals M z (mark M z i) b = ChordCore.target (!b) ++
      ReadChain.signals (others M z i).length (!b) := by
  rw [signals,child_mark M z hi,extra_eq M z hi]

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.lead_color
#print axioms SmithOdd.Short.Geometry.groups_eq
