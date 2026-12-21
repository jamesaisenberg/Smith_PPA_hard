import RowNormal
/-! Interface to the compact table, including the entry link, chord,
and the redirect to terminal zero in the active row. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected
namespace Frame
variable {F : Frame} {i : ℕ} {C : ChordRing}

def combine (C : ChordRing) (t h : Color ℕ) (x : ℕ) :=
  if x < C.r then t x else h (x-C.r)

theorem pin_color (t h : Color ℕ) {x : ℕ} (hx : x < C.r) : combine C t h x = t x :=
  ite_eq_left hx

@[simp] theorem row_color (C : ChordRing) (t h : Color ℕ) (k : ℕ) :
    combine C t h (C.r+k) = h k := by simp [combine]

theorem round_iff (hn : C.n = F.B.size i) (hl : C.l = 11) (f : Color ℕ)
    (m : ℕ → Bool) (c : Bool) :
    F.Round i c m (fun k => f (C.r+k)) ↔
      Respects (C.cycle m) f ∧ (c = false → f (C.r+C.l) = f (C.r+(C.l+6))) := by
  rw [C.cycle_iff,hl,hn]
  rfl

theorem passive_round (hn : C.n = F.B.size i) (hl : C.l = 11) (t h : Color ℕ)
    (b : Bool) :
    Respects (C.physical 0 false (Ring.alt b)) (combine C t h) ↔
      (t 0 = h 0 ∧ F.Round i false (Ring.alt b) h) ∧ Respects C.body (combine C t h) := by
  have he := round_iff hn hl (combine C t h) (Ring.alt b) false
  simp only [row_color,forall_const] at he
  have h0 : combine C t h C.r = h 0 := row_color C t h 0
  have nil : Respects [] (combine C t h) := by simp [Respects]
  rw [ChordRing.physical,respects_append,respects_append]
  simp only [Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,ChordRing.chord,
    respects_cons,nil,and_true,pin_color t h C.many,h0,row_color]
  tauto

theorem active_round (hn : C.n = F.B.size i) (hl : C.l = 11)
    {j : ℕ} (hj : j ≠ 0) (c : Bool) (m : ℕ → Bool) (t h : Color ℕ) :
    Respects (C.physical j c m) (combine C t h) ↔
      F.Round i c m h ∧ Respects C.body (combine C t h ∘ C.redirect j) := by
  have he := round_iff hn hl (combine C t h) m c
  simp only [row_color] at he
  rw [C.active_iff _ _ hj,he,and_assoc]
  simp only [row_color]

def realized (S : ResponseSpec C) (b : Bool) (t : Color ℕ) (k : ℕ) :=
  t (S.project b k)

theorem response_iff (hn : C.n = F.B.size i) (hl : C.l = 11)
    (S : ResponseSpec C) (b : Bool) (t h : Color ℕ) :
    (t 0 = h 0 ∧ F.Round i false (Ring.alt b) h) ∧ Respects C.body (combine C t h) ↔
    Respects (S.target b) t ∧ ∀ k < F.B.size i, h k = realized S b t k := by
  rw [← passive_round hn hl,S.realizes,respects_congr (fun x hx => pin_color t h (S.terminal b x hx))]
  apply and_congr_right
  intro _
  rw [← hn]
  exact forall_congr' fun k => forall_congr' fun hk => by
    rw [row_color,pin_color _ _ (S.bound b k hk)]
    rfl

variable {v : Move} {a : ℕ}
theorem Hole.active_port (hv : F.Hole a v) (hn : v.ring ≠ 0) :
    a = F.B.pos v.ring v.slot := by
  have hz : v.slot ≠ 0 := fun h => hn (hv.free.2.2.1 h)
  have he := hv.label
  rw [Move.label,ite_eq_right hz,atCore] at he
  split at he
  · exact (hn ((F.B.pos_eq hv.free.1 hv.free.2.1 F.B.root F.end_lt).mp he).1).elim
  · exact he.symm

theorem Hole.root_port (hv : F.Hole a v) (hr : v.ring = 0) (ha : a ≠ 1) :
    a = if v.slot = 0 then 0 else F.B.pos 0 v.slot := by
  have he := hv.label
  rw [Move.label,hr,atCore,ite_eq_right ha] at he
  exact he.symm

theorem Hole.redirect_child (hv : F.Hole a v) {k : ℕ} (hi : i ∈ F.B.children)
    (hk : k < F.B.size i) :
    F.redirect a (F.B.pos i k) = if i = v.ring ∧ k = v.slot then 0 else F.B.pos i k := by
  have hm := F.B.pos_mem (F.B.child hi) hk
  rw [redirect,F.normal hm]
  by_cases h : v.ring = 0
  · have ha : F.B.pos i k ≠ a := by
      intro he
      have hh := hv.label
      rw [←he,F.normal hm,Move.label,h] at hh
      split at hh
      · exact F.B.pos_ne _ _ hh.symm
      · have ht := hv.free.2.1
        rw [h] at ht
        exact F.B.child_ne hi (((F.B.pos_eq F.B.root ht (F.B.child hi) hk).mp hh).1.symm)
    simp [ha,h,F.B.child_ne hi]
  · simp only [hv.active_port h,F.B.pos_eq (F.B.child hi) hk hv.free.1 hv.free.2.1]

end Frame

variable (M : Networks) (z : Known)

def signals (i : ℕ) (b : Bool) := ChordCore.target (!b) ++
  ReadChain.signals (extra M z (child M z i)) (!b)

theorem row_response {i : ℕ} (hi : i ∈ (board M z).children)
    (b : Bool) (t h : Color ℕ) :
    (t 0 = h 0 ∧ (frame M z).Round i false (Ring.alt b) h) ∧
    Respects (chain M z i).ring.body (Frame.combine (chain M z i).ring t h) ↔
    Respects (signals M z i b) t ∧ ∀ k < (board M z).size i,
      h k = Frame.realized (chain M z i).response b t k := by
  obtain ⟨hn,hl⟩ := chain_size M z hi
  rw [Frame.response_iff (F := frame M z) hn hl (chain M z i).response]
  rw [chain,(CompactChain.layout _).2.2.2.2]
  rfl

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.row_response
#print axioms SmithOdd.Short.Geometry.Frame.active_round
