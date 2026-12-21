import ActiveTest

/-! Locate the distinguished read of each logical bit directly in the
selector table. Only the Y writer borrows an external signal. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected Steps Visits Short.Tape
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable (M : Networks) (z : Known)

def owner (i : ℕ) :=
  if i = y M z then 4 else if i = x M z then 0 else if i = 1 then 2 else Slots.mainKey i

def offset (i : ℕ) := Slots.left M z (owner M z i)
def fixedBit (i : ℕ) := decide (i ≠ x M z ∧ i ≠ 1)

def Home (i : ℕ) (b : Sel) :=
  b.2.2.2 = (i,false) ∧ b.1.1 ≠ i ∧ b.2.1.1 ≠ i ∧ b.2.2.1.1 ≠ i ∧
  (i = y M z ∨ b.1 = (0,fixedBit M z i))

theorem gate_separate {g : Net.Gate} (hg : g ∈ F M z ++ G M z) :
    g.1 ≠ y M z ∧ g.1 ≠ x M z ∧ g.1 ≠ 1 ∧ g.1 ≠ 0 := by
  rcases List.mem_append.mp hg with h|h
  · have hh : g.1 ∈ Net.names (F M z) := List.mem_map_of_mem h
    rw [F_names,Net.window_mem] at hh
    unfold y x at *
    omega
  · have hh : g.1 ∈ Net.names (G M z) := List.mem_map_of_mem h
    have he : g.1 ∈ 1 :: Net.names (G M z) := List.mem_cons_of_mem _ hh
    rw [totalL,Net.window_mem] at he
    rw [G_names,Net.window_mem] at hh
    unfold y x
    omega

theorem gate_center (H : Guard) (Q : List Net.Gate) {g : Net.Gate} (hg : g ∈ Q) :
    ∃ c ∈ writes H Q, c.main = wr g ∧ c.target = g.1 := by
  induction Q generalizing H with
  | nil => contradiction
  | cons f Q ih =>
    rcases List.mem_cons.mp hg with rfl|hg
    · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
    obtain ⟨c,hc,he⟩ := ih (H ++ [(wr f,true)]) hg
    exact ⟨c,List.mem_cons_of_mem _ hc,he⟩

theorem gate_home {g : Net.Gate} (hg : g ∈ F M z ++ G M z) :
    Home M z g.1 (wr g) := by
  obtain ⟨h1,h2,h3,h4⟩ := gate_separate M z hg
  have hct : ∃ c ∈ run M z, c.main = wr g ∧ c.target = g.1 := by
    rcases List.mem_append.mp hg with h|h
    · obtain ⟨c,hc,he⟩ := gate_center (away M z) _ h
      exact ⟨_,by simp [run,hc],he⟩
    obtain ⟨c,hc,he⟩ := gate_center (back M z) _ h
    refine ⟨flip c,?_,he⟩
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_reverse.mpr
      (List.mem_cons_of_mem _ hc)))
  obtain ⟨c,hc,hm,ht⟩ := hct
  have hh := verified_safe M z _ hc (by rwa [ht])
  rw [isolated,hm,ht] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,.inr (by simp [wr,Script.hot,fixedBit,h2,h3])⟩

theorem owner_home {i : ℕ} (hi : i ∈ ids M z) :
    ∃ b, (owner M z i,b) ∈ Slots.table M z ∧ Home M z i b := by
  have hxy : x M z ≠ y M z := by unfold x y; omega
  have h1 : 1 ≠ x M z := by unfold x Tape.T; omega
  have h2 : 1 ≠ y M z := by unfold y Tape.T; omega
  have hs (h : i ∈ Net.names (F M z ++ G M z)) :
      ∃ b, (owner M z i,b) ∈ Slots.table M z ∧ Home M z i b := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    obtain ⟨hy,hx,hc,_⟩ := gate_separate M z hg
    simp only [owner,ite_eq_right hy,ite_eq_right hx,ite_eq_right hc]
    exact ⟨wr g,List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Slots.writer) hg)),gate_home M z hg⟩
  rcases (split_ids M z i).mp hi with (rfl|h)|rfl|rfl|h
  · have hc := cc_safe M z
    simp only [owner,ite_eq_right h2,ite_eq_right h1]
    refine ⟨finishC M z,by simp [Slots.table],hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,.inr ?_⟩
    simp [finishC,Script.cold,fixedBit]
  · exact hs (by rw [Record.names_append]; exact List.mem_append_right _ h)
  · have hc := (first_safe M z).1
    simp only [owner,ite_eq_right hxy]
    refine ⟨beginX M z,by simp [Slots.table],hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,.inr ?_⟩
    simp [beginX,Script.cold,fixedBit]
  · have hc := (first_safe M z).2
    simp only [owner]
    exact ⟨chooseY M z,by simp [Slots.table],hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,.inl rfl⟩
  · exact hs (by rw [Record.names_append]; exact List.mem_append_left _ h)

theorem owner_domain {i : ℕ} (hi : i ∈ ids M z) : Slots.domain M z (owner M z i) := by
  obtain ⟨b,hb,_⟩ := owner_home M z hi
  exact List.mem_map_of_mem (f := Prod.fst) hb

theorem resolved {i : ℕ} (hi : i ∈ ids M z) :
    Home M z i (Slots.resolve M z (owner M z i)) := by
  obtain ⟨b,hb,he⟩ := owner_home M z hi
  rw [Slots.resolve_eq _ hb]
  exact he

theorem owner_cost : _root_.SmithOdd.Tape.Names encKnown (owner M) := by
  have hx := ComputableInPolyTime.fst encKnown encNat
  have hi := ComputableInPolyTime.snd encKnown encNat
  exact ite_decide (hi.decide_eq' ((y_poly M).comp hx)) (.const 4)
    (ite_decide (hi.decide_eq' ((x_poly M).comp hx)) (.const 0)
      (ite_decide (hi.decide_eq' (.const 1)) (.const 2) (Slots.mainKey_poly hi)))

theorem offset_cost : _root_.SmithOdd.Tape.Names encKnown (offset M) :=
  Slots.left_poly M (.fst _ _) (owner_cost M)

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.owner_home
#print axioms SmithOdd.Short.Geometry.offset_cost
