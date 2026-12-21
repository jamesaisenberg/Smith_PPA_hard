import CableColors
/-! Translate the three shared junctions and the fixed control into
literal equations on the data and program sides of each read. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape
variable {M : Networks} {z : Known}

def Side (f d p : Color ℕ) :=
  p 8 = d 30 ∧ p 10 = d 32 ∧ p 12 = d 34 ∧
  p 9 = f 30 ∧ p 11 = f 32 ∧ p 13 = f 34

def targetPins (s : Bool) (p : Color ℕ) :=
  [p 2,p 3,p 4,p 5,p 6,p (if s then 7 else 13)]

def Tie (x : ℕ) (s a : Bool) (f d p : Color ℕ) :=
  (if s then Side f d p else Respects (signal 7 a) p) ∧
    targetPins s p = (six (x+19) false true).map d

def through (p : Color ℕ) := p 8 = p 9 ∧ p 10 = p 11 ∧ p 12 = p 13
def Desired (x : ℕ) (p d : Color ℕ) := send p 2 6 = (six (x+19) false true).map d

def agreesOff (f d : Color ℕ) := ∀ k, k ≠ 30 → k ≠ 32 → k ≠ 34 → d k = f k

theorem Side.restores {f d p : Color ℕ} (h : Side f d p) (ht : through p)
    (hg : agreesOff f d) : d = f := by
  funext k
  by_cases h1 : k = 30
  · subst k; exact h.1.symm.trans (ht.1.trans h.2.2.2.1)
  by_cases h2 : k = 32
  · subst k; exact h.2.1.symm.trans (ht.2.1.trans h.2.2.2.2.1)
  by_cases h3 : k = 34
  · subst k; exact h.2.2.1.symm.trans (ht.2.2.trans h.2.2.2.2.2)
  exact hg k h1 h2 h3

theorem tie_color (Y I x : ℕ) (s a : Bool) (t : Color ℕ) (h : s = true → I = Y) :
    Respects (tie Y I x s a) t ↔
      Tie x s a (t ∘ contact) (t ∘ dataPin Y) (palette t I) := by
  rw [tie,respects_append,zip_color _ _ _ (by cases s <;> rfl),List.map_map,Tie]
  apply and_congr
  · cases s
    · exact _root_.SmithOdd.Tape.rename_respects _ _ _
    · rw [h rfl]
      simp [ctl,plugs,Side,palette,dataPin,Respects]
  · cases s <;> rfl

theorem plain {f d p : Color ℕ} {x : ℕ} {s a : Bool}
    (h : Tie x s a f d p) (ht : through p) : Desired x p d := by
  cases s
  · have hc : Respects (signal 7 a) p := h.1
    have he : p 7 = p 13 := by
      rw [signal_iff] at hc
      unfold through at ht
      cases a <;> simp at hc <;> grind
    have he' : send p 2 6 = targetPins false p := by
      change [p 2,p 3,p 4,p 5,p 6,p 7] = [p 2,p 3,p 4,p 5,p 6,p 13]
      rw [he]
    exact he'.trans h.2
  · exact h.2

theorem target_eq (p : Color ℕ) (c b : Bool) :
    Respects (ChordCore.target (!b)) (feed c p) ↔
    c = p 1 ∧ through p ∧ Respects (signal 2 b) p := by
  rw [ChordCore.target,respects_append,Bool.not_not]
  have he : Respects (signal 2 b) (feed c p) ↔ Respects (signal 2 b) p := by
    apply Pairing.respects_congr
    intro i hi
    rw [(Schedule.Grid.signal_ends ..).mem_iff,List.mem_range'_1] at hi
    exact ite_eq_right (by omega : i ≠ 0)
  simp only [he,respects_cons,through]
  have hn : Respects [] (feed c p) := by simp [Respects]
  simp only [hn,and_true,and_assoc]
  rfl

theorem sig_eq {i : ℕ} (hi : i ∈ ids M z) (p : Color ℕ) (c b : Bool) :
    Respects (signals M z (mark M z i) b) (feed c p) ↔
    (c = p 1 ∧ through p ∧ Respects (signal 2 b) p) ∧
      Respects (groups 14 (others M z i).length (!b)) (feed c p) := by
  rw [groups_eq M z hi,respects_append,target_eq]
  rfl

def bundle (M : Networks) (z : Known) (i : ℕ) (f d g p : Color ℕ) :=
  g (mark M z i) = p 1 ∧ Tie (offset M z i) (decide (i = y M z)) (fixedBit M z i) f d p ∧
  send p 14 (6*(others M z i).length) = (cables (offset M z i) (others M z i)).map d

def wired (M : Networks) (z : Known) (f d g : Color ℕ) (p : Palette) :=
  Respects (spacers M z ++ (channel M z 0).flatMap fixedData) d ∧
  ∀ i ∈ ids M z, bundle M z i f d g (p (mark M z i))

theorem bridge_eq (M : Networks) (z : Known) (t : Color ℕ) :
    Respects (bridges M z) t ↔ wired M z (t ∘ contact) (t ∘ dataSide M z)
      (t ∘ (board M z).pos 0) (palette t) := by
  rw [bridges,respects_append,ground,_root_.SmithOdd.Tape.rename_respects,wired]
  apply and_congr_right
  intro _
  have he (A : List ℕ) (f : ℕ → Pairing.Wiring) :
      Respects (A.flatMap f) t ↔ ∀ i ∈ A, Respects (f i) t := by
    simp only [Respects,List.forall_mem_flatMap]
  rw [he]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [harness,lead,respects_cons,respects_append,ties,extensions,more_color,
    tie_color (borrow M z) (mark M z i) _ (decide (i = y M z)) _ t
      (fun e => congrArg (mark M z) (of_decide_eq_true e))]
  rfl

theorem data_off (M : Networks) (z : Known) (t : Color ℕ) :
    agreesOff (t ∘ contact) (t ∘ dataSide M z) := by
  intro k h1 h2 h3
  simp [dataSide,dataPin,h1,h2,h3]

theorem write_wired {f d g : Color ℕ} {p : Palette}
    (h : wired M z f d g p) (he : agreesOff f d) : Bridges M z (bridges M z) f g p := by
  intro t ha
  have hp : palette t = p := funext fun i => funext (ha.2.2 i)
  have hs := (h.2 _ (y_id M z)).2.1.1
  simp only [decide_true,ite_true,Side] at hs
  have hd : t ∘ dataSide M z = d := by
    funext k
    by_cases h1 : k = 30
    · subst k; exact (ha.2.2 _ _).trans hs.1
    by_cases h2 : k = 32
    · subst k; exact (ha.2.2 _ _).trans hs.2.1
    by_cases h3 : k = 34
    · subst k; exact (ha.2.2 _ _).trans hs.2.2.1
    exact (data_off M z t k h1 h2 h3).trans ((congrFun ha.1 k).trans (he k h1 h2 h3).symm)
  rw [bridge_eq,hd,ha.1,hp]
  refine ⟨h.1,fun i hi => ⟨?_,(h.2 i hi).2⟩⟩
  have hm := marker_lt (mark_mem M z hi)
  exact (ha.2.1 _ (by rw [end_slot]; omega)).trans (h.2 i hi).1

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.bridge_eq
#print axioms SmithOdd.Short.Geometry.write_wired
