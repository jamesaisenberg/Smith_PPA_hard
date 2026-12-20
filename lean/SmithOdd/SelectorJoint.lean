module
public import SmithOdd.SelectorSchedule
public import SmithOdd.SelectorReads

/-! Join the unsuppressed 38-contact third row to the 58-position child.
Two caps and a continuation are removed before any calculation with the two A signals. -/
@[expose] public section
namespace SmithOdd.SelectorBlock
open Network Pairing ChordCore

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def port (i : ℕ) := [0,5,21,24,25,22,23,26,30,31,32,33,34,35][i]?.getD 0

def outside (a t x : Bool) :=
  let r := removeAt 0 (removeAt 30 (removeAt 32 (removeAt 34 thirdRow)))
  r ++ [(0,37),(13,14),(27,28),(35,36)] ++ signal 1 t ++ signal 7 x ++
    signal 15 a ++ signal 29 a

def failed (t : Bool) (i : ℕ) := (if t then [1,3,4,6,7,10] else [3,4]).contains i

theorem failure (a t x : Bool) (h : (t && !x) = false) :
    Respects (outside a t x) (failed t) ∧ ∀ i < 14, failed t (port i) = false := by
  have hx : (outside a t x).all (fun e => failed t e.1 == failed t e.2) = true ∧
      ∀ i : Fin 14, failed t (port i) = false := by
    revert h
    cases a <;> cases t <;> cases x <;> decide +kernel
  exact ⟨fun e he => beq_iff_eq.mp (List.all_eq_true.mp hx.1 e he),fun i hi => hx.2 ⟨i,hi⟩⟩

def project (a : Bool) (i : ℕ) :=
  (if a then [0,4,1,4,4,1,4,4,4,4,4,1,1,1,1,3,4,1,3,4,1,1,3,4,3,4,7,7,7,7,8,9,7,8,9,0,0,0]
   else [0,2,1,2,2,1,2,2,2,2,2,1,1,1,1,3,3,1,1,2,2,2,1,2,3,3,7,7,7,7,7,9,9,11,11,0,0,0])[i]?.getD 0

theorem project_bound : ∀ (a : Bool) (i : Fin 38), project a i < 14 := by decide +kernel

private theorem empty (f : Color ℕ) : Respects [] f := by simp [Respects]

theorem extend_color (a : Bool) (f : Color ℕ) (h : Respects (exterior a) f) :
    Respects (outside a true false) (f ∘ project a) ∧
      ∀ i < 14, f (project a (port i)) = f i := by
  simp only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and]
  cases a
  · have ho : outside false true false = [(3,4),(9,19),(23,8),(18,22),(28,29),(17,14),(24,15),(16,25),(10,1),(2,11),(6,7),(12,13),(20,21),(26,27),(36,37),(0,37),(13,14),(27,28),(35,36),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(15,16),(17,18),(19,20),(29,30),(31,32),(33,34)] := by decide +kernel
    have he : exterior false = [(0,13),(1,5),(2,6),(3,4),(7,8),(9,10),(11,12)] := by decide +kernel
    rw [he] at h
    rw [ho]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,Bool.false_eq_true,ite_false,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at *
    grind
  · have ho : outside true true false = [(3,4),(9,19),(23,8),(18,22),(28,29),(17,14),(24,15),(16,25),(10,1),(2,11),(6,7),(12,13),(20,21),(26,27),(36,37),(0,37),(13,14),(27,28),(35,36),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(15,18),(17,20),(19,16),(29,32),(31,34),(33,30)] := by decide +kernel
    have he : exterior true = [(0,13),(1,2),(3,5),(4,6),(7,10),(9,12),(11,8)] := by decide +kernel
    rw [he] at h
    rw [ho]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,ite_true,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at *
    grind


theorem restrict_color (a : Bool) (g : Color ℕ) :
    Respects (outside a true false) g ↔
      Respects (exterior a) (g ∘ port) ∧ ∀ i < 38, g i = g (port (project a i)) := by
  simp only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and]
  cases a
  · have ho : outside false true false = [(3,4),(9,19),(23,8),(18,22),(28,29),(17,14),(24,15),(16,25),(10,1),(2,11),(6,7),(12,13),(20,21),(26,27),(36,37),(0,37),(13,14),(27,28),(35,36),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(15,16),(17,18),(19,20),(29,30),(31,32),(33,34)] := by decide +kernel
    have he : exterior false = [(0,13),(1,5),(2,6),(3,4),(7,8),(9,10),(11,12)] := by decide +kernel
    rw [ho,he]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,Bool.false_eq_true,ite_false,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    grind
  · have ho : outside true true false = [(3,4),(9,19),(23,8),(18,22),(28,29),(17,14),(24,15),(16,25),(10,1),(2,11),(6,7),(12,13),(20,21),(26,27),(36,37),(0,37),(13,14),(27,28),(35,36),(1,4),(3,6),(5,2),(7,8),(9,10),(11,12),(15,18),(17,20),(19,16),(29,32),(31,34),(33,30)] := by decide +kernel
    have he : exterior true = [(0,13),(1,2),(3,5),(4,6),(7,10),(9,12),(11,8)] := by decide +kernel
    rw [ho,he]
    simp only [respects_cons,empty,and_true,Function.comp_apply,project,port,ite_true,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    grind


def Joint (a t x : Bool) (w : Wiring) :=
  ∀ g h : Color ℕ, (∀ i < 14, g (port i) = h i) → Respects (outside a t x) g →
    Respects w h → (∀ i < 38, g i = h 0) ∧ (∀ i < 72, h i = h 0)

theorem failure_joint (a t x : Bool) (w : Wiring) (h : (t && !x) = false) :
    ¬Joint a t x w := by
  obtain ⟨hc,ha⟩ := failure a t x h
  intro hj
  have hh := (hj _ (fun _ => false) ha hc (fun _ _ => rfl)).1 3 (by decide)
  cases t <;> contradiction

theorem joint_active (a t x : Bool) {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 58 19 25 j c m) :
    ¬Joint a t x (ChordChild.physical j c m) := by
  by_cases htx : (t && !x) = false
  · exact failure_joint _ _ _ _ htx
  obtain ⟨rfl,rfl⟩ : t = true ∧ x = false := by cases t <;> cases x <;> simp_all
  obtain ⟨hr,i,hi,hne⟩ := ChordChild.active_cut h a
  obtain ⟨hc,he⟩ := respects_append.mp hr
  obtain ⟨hw,ha⟩ := extend_color a _ he
  exact fun hj => hne ((hj _ _ ha hw hc).2 i (by omega))

theorem joint_passive (a t x : Bool) {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Passive 58 19 25 c m) :
    Joint a t x (ChordChild.physical 0 c m) ↔ (t && !x) = true := by
  constructor
  · exact fun hj => Bool.eq_true_of_not_eq_false fun h => failure_joint a t x _ h hj
  · intro htx
    obtain ⟨rfl,rfl⟩ : t = true ∧ x = false := by simpa using htx
    intro g u ha hg hu
    obtain ⟨he,hp⟩ := (restrict_color a g).mp hg
    have hc := ChordChild.phase_connected h a
      (respects_append.mpr ⟨hu,SelectorWriter.exterior_transfer a ha he⟩)
    refine ⟨?_,hc⟩
    intro i hi
    have hb : project a i < 14 := project_bound a ⟨i,hi⟩
    exact (hp i hi).trans ((ha _ hb).trans (hc _ (by omega)))


namespace Return
open SelectorReads

/-- The physical return runs from terminal 13 via 35,36,37 to 0.
Insert the other occurrences between 37 and 0. -/
def opened (a t x : Bool) := (outside a t x).erase (0,37)

theorem open_iff (a t x : Bool) (g : Paint) :
    Respects (outside a t x) g ↔ Respects (opened a t x) g ∧ g 37 = g 0 := by
  have he : (0,37) ∈ outside a t x := by simp [outside]
  have hp : ((0,37) :: opened a t x).Perm (outside a t x) := (List.perm_cons_erase he).symm
  have h : Respects (outside a t x) g ↔ Respects ((0,37) :: opened a t x) g :=
    ⟨fun h e he => h _ (hp.mem_iff.mp he),fun h e he => h _ (hp.mem_iff.mpr he)⟩
  rw [h,respects_cons,eq_comm (a := g 0),and_comm]

def Expanded (a t x : Bool) (w : Wiring) (rs : Reads) :=
  ∀ g h : Paint, ∀ gs, (∀ i < 14, g (port i) = h i) → Respects (opened a t x) g →
    Chain rs gs (g 37) (g 0) → Respects w h →
    (∀ i < 38, g i = h 0) ∧ (∀ i < 72, h i = h 0) ∧ (∀ v ∈ gs, uniform v (h 0))

theorem expanded_iff (a t x : Bool) (w : Wiring) (rs : Reads) :
    Expanded a t x w rs ↔ Joint a t x w := by
  constructor
  · intro h g u ha hw hc
    obtain ⟨ho,he⟩ := (open_iff ..).mp hw
    obtain ⟨gs,hg⟩ := (chain_iff_eq rs _ _).mpr he
    obtain ⟨hl,hr,_⟩ := h g u gs ha ho hg hc
    exact ⟨hl,hr⟩
  · intro h g u gs ha ho hg hc
    obtain ⟨he,_,hu⟩ := (chain_iff ..).mp hg
    obtain ⟨hl,hr⟩ := h g u ha ((open_iff ..).mpr ⟨ho,he⟩) hc
    rw [hl 37 (by decide)] at hu
    exact ⟨hl,hr,hu⟩

theorem original_holes (a t x : Bool) (rs : Reads) {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 58 19 25 j c m) :
    ¬Expanded a t x (ChordChild.physical j c m) rs :=
  fun he => joint_active a t x h ((expanded_iff ..).mp he)

theorem phases (a t x : Bool) (rs : Reads) {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Passive 58 19 25 c m) :
    Expanded a t x (ChordChild.physical 0 c m) rs ↔ (t && !x) = true :=
  (expanded_iff ..).trans (joint_passive _ _ _ h)

/-- While a new read switches, the other thirteen terminal colors in
the contracted body all agree. The physical writer can be restored
with those colors independent of the color at its open pivot. -/
theorem restore (a t x : Bool) {g : Paint} (hg : Respects (body a) g) :
    ∃ h : Paint, Respects (opened a t x) h ∧
      (∀ i < 14, h (port i) = g i) ∧ h 37 = g 13 ∧ h 0 = g 0 := by
  have hz : 0 ∉ ends (opened a t x) := by
    cases a <;> cases t <;> cases x <;> decide +kernel
  have hp : ∀ i : Fin 14, port i = 0 ↔ i.val = 0 := by decide +kernel
  let h : Paint := fun i => if i = 0 then g 0 else g 1
  have hu := (body_iff _ _).mp hg
  refine ⟨h,?_,?_,(hu 13 (by decide) (by decide)).symm,rfl⟩
  · intro e he
    have he' := endpoints (Or.inl he)
    have hn : e.1 ≠ 0 := fun hf => hz (hf ▸ he'.1)
    have hm : e.2 ≠ 0 := fun hf => hz (hf ▸ he'.2)
    simp [h,hn,hm]
  · intro i hi
    by_cases he : i = 0
    · subst i; rfl
    · have hn : port i ≠ 0 := mt (hp ⟨i,hi⟩).mp he
      simpa [h,hn] using (hu i (by omega) hi).symm


/-- Every new active position of a read switch admits a nonconstant
coloring even with the full writer attached. The rest of the read chain
can use either direction and arbitrary values. -/
theorem new_holes (a t x rev : Bool) (L R : Reads) (i : Fin 4) (q r : Bool)
    (row : SixSwitch.Row) (hj : row.hole ≠ 0) :
    ∃ f h A B aux,
      Respects (opened a t x) h ∧
      Respects (ChordCore.target true).tail (h ∘ port) ∧
      f 0 = h 0 ∧ f 1 = h (port 1) ∧ Respects caps f ∧
      Chain L A (h 37) (f (first rev)) ∧ Chain R B (f (last rev)) (h 0) ∧
      Respects (SelectorReads.rest rev i) f ∧
      SixSwitch.Fits row (f 0) (f (partner 0 (prior rev i))) (f (cmd rev i).1)
        (f (cmd rev i).2) q r aux ∧ ∃ k < 8, f k ≠ f 0 := by
  obtain ⟨f,g,A,B,aux,⟨hg,h0,h1,hc,hl,hr⟩,hs,hw,hk⟩ :=
    switch_cut a rev L R i q r row hj
  obtain ⟨h,ho,ha,he,hz⟩ := restore a t x hg
  refine ⟨f,h,A,B,aux,ho,?_,h0.trans hz.symm,h1.trans (ha 1 (by decide)).symm,hc,
    by rwa [he],by rwa [hz],hs,hw,hk⟩
  have hb : ∀ j ∈ ends (ChordCore.target true).tail, j < 14 := by
    have hn : (ends (ChordCore.target true).tail).all (fun j => decide (j < 14)) = true := by
      decide +kernel
    simpa [List.all_eq_true] using hn
  exact (respects_congr (fun j hj => ha j (hb j hj))).mpr (respects_append.mp hg).1

end Return
end SmithOdd.SelectorBlock
