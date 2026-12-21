import TieSpec
/-! The passive signals seen on the data side, including the complemented
permutation at the distinguished read. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape

variable {M : Networks} {z : Known} {b : ℕ → Bool} {f d g p : Color ℕ}
  {i : ℕ} {P : Palette}

def responses (M : Networks) (z : Known) (i : ℕ) (b : Bool) (d : Color ℕ) :=
  Respects (signal (offset M z i+19) (!b)) d ∧
    ∀ s ∈ others M z i, Respects (signal s.1 ((!b) ^^ s.2.2)) d

def neutral (M : Networks) (z : Known) := spacers M z ++ (channel M z 0).flatMap fixedData

theorem perm_respects {W D : Pairing.Wiring} (h : W.Perm D) (f : Color ℕ) :
    Respects W f ↔ Respects D f := by
  simp only [Respects,h.mem_iff]

theorem flat_respects {α : Type} (A : List α) (w : α → Pairing.Wiring) (f : Color ℕ) :
    Respects (A.flatMap w) f ↔ ∀ i ∈ A, Respects (w i) f := by
  simp only [Respects,List.forall_mem_flatMap]

theorem raw_channel (hi : i ∈ ids M z) (b : ℕ → Bool) (d : Color ℕ) :
    Respects ((channel M z i).flatMap (raw (assignment M z b))) d ↔
    responses M z i (b (mark M z i)) d := by
  have h0 := ((id_iff M z i).mp hi).1.ne'
  have he (s) (hs : s ∈ channel M z i) : s.2.1 = i :=
    beq_iff_eq.mp (List.mem_filter.mp hs).2
  let w := fun s : Read => signal s.1 ((!b (mark M z i)) ^^ s.2.2)
  have hh : (channel M z i).flatMap (raw (assignment M z b)) = (channel M z i).flatMap w := by
    apply List.flatMap_congr
    intro s hs
    simp [raw,Block.read,he s hs,assignment,h0,w]
  rw [hh,←perm_respects ((ordered M z hi).flatMap_right w),flat_respects,List.forall_mem_cons]
  simp [w,headRead,responses]

theorem data_iff (M : Networks) (z : Known) (b : ℕ → Bool) (d : Color ℕ) :
    Respects (Data M z b) d ↔ Respects (neutral M z) d ∧
      ∀ i ∈ ids M z, responses M z i (b (mark M z i)) d := by
  have hh : (channel M z 0).flatMap (raw (assignment M z b)) = (channel M z 0).flatMap fixedData := by
    apply List.flatMap_congr
    intro s hs
    have he : s.2.1 = 0 := beq_iff_eq.mp (List.mem_filter.mp hs).2
    simp [raw,Block.read,he,assignment,fixedData]
  rw [Data,perm_respects (by_channel M z _),List.flatMap_cons,hh,←List.append_assoc,
    respects_append,flat_respects]
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun hi => raw_channel hi b d

theorem passive_channel (hi : i ∈ ids M z)
    (h : bundle M z i f d g p) (ht : through p) (b : Bool) :
    Respects (signals M z (mark M z i) b) (feed (g (mark M z i)) p) ↔ responses M z i b d := by
  have hc := six_color p d 2 (offset M z i+19) false true b (plain h.2.1 ht)
  rw [Bool.xor_true] at hc
  have hm := cables_color (feed (g (mark M z i)) p) d 14 (offset M z i) (!b)
    (others M z i) ((feed_send _ _ _ _ (by decide)).trans h.2.2)
  rw [sig_eq hi,hc,hm,responses]
  exact and_congr (by rw [and_iff_right h.1,and_iff_right ht]) Iff.rfl

theorem data_ident {t : Color ℕ} (h : Respects (bridges M z) t)
    (ha : agrees M z b (t ∘ (board M z).pos 0) (palette t)) :
    t ∘ dataSide M z = t ∘ contact := by
  have hs := (((bridge_eq M z t).mp h).2 _ (y_id M z)).2.1.1
  simp only [decide_true,ite_true] at hs
  have ht := ((sig_eq (y_id M z) _ _ _).mp (ha _ (y_pin M z))).1.2.1
  exact hs.restores ht (data_off M z t)

theorem links_read (M : Networks) (z : Known) (b : ℕ → Bool) (t : Color ℕ)
    (h : Respects (bridges M z) t) (ha : agrees M z b (t ∘ (board M z).pos 0) (palette t)) :
    Respects (Data M z b) (t ∘ contact) := by
  have hw := (bridge_eq M z t).mp h
  rw [data_ident h ha] at hw
  refine (data_iff M z b _).mpr ⟨hw.1,?_⟩
  intro i hi
  have hs := ha _ (mark_mem M z hi)
  have ht := ((sig_eq hi _ _ _).mp hs).1.2.1
  exact (passive_channel hi (hw.2 i hi) ht _).mp hs

def basePaint (g d : Color ℕ) (I x : ℕ) (s : Bool) (k : ℕ) :=
  if k ≤ 1 then g I
  else if k = 2 then d (x+19)
  else if k = 3 then d (x+22)
  else if k = 4 then d (x+23)
  else if k = 5 then d (x+20)
  else if k = 6 then d (x+21)
  else if s && decide (8 ≤ k) then
    if k ≤ 9 then d 30 else if k ≤ 11 then d 32 else d 34
  else d (x+24)

def paint (M : Networks) (z : Known) (g d : Color ℕ) (i k : ℕ) :=
  if k < 14 then basePaint g d (mark M z i) (offset M z i) (decide (i = y M z)) k
  else assignList 14 ((cables (offset M z i) (others M z i)).map d) k

theorem basePaint_spec (g d : Color ℕ) (I x : ℕ) (s a : Bool) (p : Color ℕ)
    (h : ∀ k < 14, p k = basePaint g d I x s k) :
    g I = p 1 ∧ through p ∧ Tie x s a d d p := by
  simp only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and] at h
  cases s <;> cases a <;> simp [Tie,through,Side,signal,Respects,targetPins,six] <;>
    simp [basePaint] at h <;> grind

theorem paint_spec (M : Networks) (z : Known) (g d : Color ℕ) (i : ℕ) :
    bundle M z i d d g (paint M z g d i) ∧ through (paint M z g d i) := by
  obtain ⟨he,ht,hx⟩ := basePaint_spec g d (mark M z i) (offset M z i) (decide (i = y M z))
    (fixedBit M z i) (paint M z g d i) (fun k hk => ite_eq_left hk)
  refine ⟨⟨he,hx,?_⟩,ht⟩
  have hh := assign_send 14 ((cables (offset M z i) (others M z i)).map d)
  rw [List.length_map,len_cables] at hh
  exact (send_congr (fun k hk _ => ite_eq_right (by omega : ¬k < 14))).trans hh

def paintAll (M : Networks) (z : Known) (g d : Color ℕ) (I : ℕ) :=
  paint M z g d (child M z I)

theorem links_write (M : Networks) (z : Known) (b : ℕ → Bool) (f g : Color ℕ)
    (h : Respects (Data M z b) f) :
    ∃ p, agrees M z b g p ∧ Bridges M z (bridges M z) f g p := by
  obtain ⟨hs,hb⟩ := (data_iff M z b _).mp h
  refine ⟨paintAll M z g f,?_,write_wired (d := f) ⟨hs,?_⟩ (fun _ _ _ _ => rfl)⟩
  · intro I hi
    obtain ⟨i,hj,rfl⟩ := (marker_iff M z I).mp hi
    rw [paintAll,child_mark M z hj]
    obtain ⟨hw,ht⟩ := paint_spec M z g f i
    exact (passive_channel hj hw ht _).mpr (hb i hj)
  · intro i hi
    rw [paintAll,child_mark M z hi]
    exact (paint_spec M z g f i).1

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.links_read
#print axioms SmithOdd.Short.Geometry.links_write
