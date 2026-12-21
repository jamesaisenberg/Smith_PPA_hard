module

public import IdleRead

@[expose] public section
/-! During the Y visit, the first signal in the idle X block is the
shared control. Split its three even contacts on the program side.
The next signal starts at 35 and reads the target itself. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape

def pread (w f : Color ℕ) (k : ℕ) :=
  if k = 29 then w 25 else if k = 30 ∨ k = 31 then w 27 else
  if k = 32 ∨ k = 33 then w 29 else if k = 34 then w 31 else f k
def dread (w f : Color ℕ) (k : ℕ) := if 29 ≤ k ∧ k < 35 then w (k-4) else f k

def split6 (w f d : Color ℕ) :=
  d 30 = w 26 ∧ d 32 = w 28 ∧ d 34 = w 30 ∧ f 30 = w 27 ∧ f 32 = w 29 ∧ f 34 = w 31

variable {M : Networks} {z : Known} {w f h C v : Color ℕ} {b a t x' : Bool}
theorem pread_off (w f : Color ℕ) : agreesOff (pread w f) (dread w f) := by
  intro k h1 h2 h3
  by_cases h : 29 ≤ k ∧ k < 35
  · obtain ⟨_,_⟩ := h
    interval_cases k <;> first | rfl | contradiction
  · simp [pread,dread,h,show k ≠ 29 by omega,show k ≠ 31 by omega,show k ≠ 33 by omega,h1,h2,h3]

theorem pread_idle (hu : Respects Fast.start (draw 28 (w 31) b f)) (hf : f 35 = w 31) :
    Respects Fast.start (draw 28 (w 25) b (pread w f)) := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  change draw 28 _ _ _ (2*j) = draw 28 _ _ _ (2*j+1)
  have ht := hu _ (List.mem_map_of_mem (f := fun i => (2*i,2*i+1)) hj)
  change draw 28 _ _ _ (2*j) = draw 28 _ _ _ (2*j+1) at ht
  by_cases hs : j ≤ 3
  · interval_cases j <;> first | rfl | exact hf.symm
  have heq (k) (hk : 6 < k) : draw 28 (w 25) b (pread w f) k = draw 28 (w 31) b f k := by
    unfold draw pread; split_ifs <;> first | rfl | omega
  rw [heq _ (by omega),heq _ (by omega)]
  exact ht

theorem first_y (M : Networks) (z : Known) : owner M z (y M z) = 4 := by simp [owner]
theorem y_slot (M : Networks) (z : Known) :
    offset M z (y M z) = 2 ∧ Slots.resolve M z (owner M z (y M z)) = chooseY M z := by
  rw [offset,first_y]
  exact ⟨rfl,Slots.resolve_eq (Slots.Y M z) (List.mem_of_getElem? (Slots.positions M z).2.2.1)⟩

theorem x_slot (M : Networks) (z : Known) :
    0 ∈ keys M z ∧ Slots.resolve M z 0 = beginX M z := by
  have hx := List.mem_of_getElem? (Slots.positions M z).2.2.2
  exact ⟨List.mem_map_of_mem (f := Prod.fst) hx,Slots.resolve_eq (Slots.X M z) hx⟩

theorem y_not_a (M : Networks) (z : Known) : A M z ≠ y M z := by unfold A y Tape.T; omega

theorem shared_fill (M : Networks) (z : Known)
    (he : Face (Block.read v (chooseY M z).1) t x' w)
    (ht : Trail (y M z) h (four 28 (beginX M z)) (w 31) b) :
    ∃ f d, PatchOK (y M z) v h d (four 28 (beginX M z)) ∧
      Respects Fast.start (draw 28 (w 25) b f) ∧ agreesOff f d ∧ split6 w f d := by
  obtain ⟨f,hf,hr⟩ := idle_fill v (d := none) ht (fun _ => rfl)
  have h35 : f 35 = h 35 := by
    have hh := hf (35,y M z,false) (by simp [four,beginX])
    rw [ReadOK,ite_eq_left rfl] at hh
    exact hh 35 (by simp [group,List.mem_range'_1])
  have hh : w 31 = h 35 := by
    unfold four beginX at ht
    cases ht with | cons h1 ht =>
      cases ht with | cons h2 _ =>
        simp [One,y_not_a] at h1 h2
        exact h1.trans h2.1
  refine ⟨pread w f,dread w f,?_,pread_idle hr (h35.trans hh.symm),pread_off w f,
    rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · simp only [ReadOK,beginX,y_not_a,↓reduceIte]
    change Respects (signal 29 (Block.read v (chooseY M z).1)) (dread w f)
    have hw := he.last
    rw [signal_iff] at hw ⊢
    exact hw
  · refine (hf s (List.mem_cons_of_mem _ hs)).congr ?_
    intro k hk
    rw [group,List.mem_range'_1] at hk
    apply ite_eq_right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl <;> simp only at hk <;> omega
end SmithOdd.Short.Geometry
