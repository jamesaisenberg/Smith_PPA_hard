module
public import Eight

/-! Append to a ring, preserving every old wire and every old contact. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

def eightCell (i : ℕ) : ℕ :=
  if i < 8 then C.pos (C.n+i) else if i < 14 then C.r+(i-8)
  else C.pos 0

def eightEmbed (i : ℕ) : ℕ :=
  if i < C.r then i else i+6

@[simp] theorem eightEmbed_pos (i : ℕ) : C.eightEmbed (C.r+i) = C.pos i := by
  unfold eightEmbed pos; split <;> omega

theorem eightEmbed_pin {i : ℕ} (hi : i < C.r) :
    C.eightEmbed i = i := ite_eq_left hi

theorem eightCell_pos {i : ℕ} (hi : i < 8) : C.eightCell i = C.pos (C.n+i) := ite_eq_left hi

theorem eightCell_pin {i : ℕ} (hi : i < 6) : C.eightCell (8+i) = C.r+i := by
  simp [eightCell,show 8+i < 14 by omega]

@[simp] theorem eightCell_p : C.eightCell 14 = C.pos 0 := rfl

def eightAppendBody := Tape.rename C.eightEmbed C.body ++ Tape.rename C.eightCell Eight.wires

private theorem eightMore {n : ℕ} (h : 0 < n) (m : ℕ) :
    positive (n+m) = positive n ++ (List.range m).map (n+·) := by
  rw [positive,List.range_add,pos_range h,List.cons_append,List.tail_cons]

private theorem eightCells : (List.range 14).map C.eightCell =
    (List.range 8).map (fun i => C.pos (C.n+i)) ++ (List.range 6).map (C.r+·) := by
  rw [show 14 = 8+6 by rfl,List.range_add,List.map_append,List.map_map]
  exact congrArg₂ List.append
    (List.map_congr_left fun _ hi => C.eightCell_pos (List.mem_range.mp hi))
    (List.map_congr_left fun _ hi => C.eightCell_pin (List.mem_range.mp hi))

theorem eightAppend_cover :
    (ends ((C.pos C.l,C.pos (C.l+6)) :: C.eightAppendBody)).Perm
      (positive (C.r+6) ++ (positive (C.n+8)).map C.pos) := by
  have h0 := C.parity.inside
  have h1 : (positive C.r).map C.eightEmbed = positive C.r := by
    conv => rhs; rw [← List.map_id (positive C.r)]
    exact List.map_congr_left fun _ hi => C.eightEmbed_pin (positive_mem.mp hi).2
  have ho : (ends ((C.pos C.l,C.pos (C.l+6)) :: Tape.rename C.eightEmbed C.body)).Perm
      (positive C.r ++ (positive C.n).map C.pos) := by
    have h := C.cover.map C.eightEmbed
    rw [List.map_append,h1,List.map_map] at h
    have he : C.eightEmbed ∘ (C.r+·) = C.pos := funext C.eightEmbed_pos
    rw [he,← Tape.rename_ends] at h
    simpa only [Tape.rename,List.map_cons,eightEmbed_pos] using h
  have hc := Eight.cover.map C.eightCell
  rw [C.eightCells,← Tape.rename_ends] at hc
  change (ends (((C.pos C.l,C.pos (C.l+6)) :: Tape.rename C.eightEmbed C.body) ++
    Tape.rename C.eightCell Eight.wires)).Perm _
  rw [ends_append,eightMore C.many,eightMore (show 0 < C.n by omega),List.map_append,List.map_map]
  rw [← Multiset.coe_eq_coe,← Multiset.coe_add,Multiset.coe_eq_coe.mpr ho,
    Multiset.coe_eq_coe.mpr hc]
  simp only [← Multiset.coe_add,Function.comp_def]
  ac_rfl

def eightGrow : ChordRing where
  r := C.r+6
  many := by omega
  n := C.n+8
  l := C.l
  parity := ⟨by have := C.parity.even; omega,C.parity.left,C.parity.right,
    C.parity.ordered,by have := C.parity.inside; omega⟩
  body := C.eightAppendBody
  cover := C.eightAppend_cover

theorem eightWhole (m : ℕ → Bool) (g : Color ℕ) :
    Respects (C.cycle m) (g ∘ C.eightEmbed) ↔
    C.path m g ∧ (m (C.n-1) = false → g (C.pos (C.n-1)) = g (C.pos 0)) := by
  have := C.parity.inside
  rw [C.cycle_iff]; simp only [Function.comp_apply,eightEmbed_pos]
  constructor
  · exact fun h => ⟨fun i hi => by simpa [show i+1 ≠ C.n by omega] using h i (by omega),
      by simpa [show C.n-1+1 = C.n by omega] using h (C.n-1) (by omega)⟩
  · rintro ⟨hp,hl⟩ i hi
    split
    · rw [show i = C.n-1 by omega]; exact hl
    exact hp i (by omega)

theorem eightLonger (m : ℕ → Bool) (g : Color ℕ) :
    Respects ((C.eightGrow).cycle m) g ↔
      C.path m g ∧ Eight.sectionOK (fun i => m (C.n+i)) (g ∘ C.eightCell) ∧
      (m (C.n-1) = false → g (C.pos (C.n-1)) = g (C.eightCell 0)) ∧
      (m (C.n+7) = false → g (C.eightCell 7) = g (C.eightCell 14)) := by
  have := C.parity.inside
  rw [cycle_iff]
  change (∀ i < C.n+8, m i = false →
    g (C.pos i) = g (C.pos (if i+1 = C.n+8 then 0 else i+1))) ↔ _
  constructor
  · intro h
    refine ⟨fun i hi => by simpa only [ite_eq_right (show i+1 ≠ C.n+8 by omega)] using h i (by omega),?_,?_,?_⟩
    · intro i hi hm
      simp only [Function.comp_apply,C.eightCell_pos (show i < 8 by omega),C.eightCell_pos (show i+1 < 8 by omega)]
      have h' := h (C.n+i) (by omega) hm
      rw [ite_eq_right (by omega),Nat.add_assoc] at h'; exact h'
    · simpa [show C.n-1+1 = C.n by omega,eightCell] using h (C.n-1) (by omega)
    · simpa [eightCell] using h (C.n+7) (by omega)
  · rintro ⟨hp,hg,h1,h2⟩ i hi hm
    by_cases hl : i+1 < C.n
    · rw [ite_eq_right (by omega)]; exact hp i hl hm
    by_cases he : i+1 = C.n
    · rw [ite_eq_right (by omega),he,show i = C.n-1 by omega]
      exact h1 (by rwa [show C.n-1 = i by omega])
    obtain ⟨k,rfl⟩ : ∃ k, i = C.n+k := ⟨i-C.n,by omega⟩
    split
    · have hk : k = 7 := by omega
      subst k; exact h2 hm
    have hk : k < 7 := by omega
    have h := hg k hk hm
    rw [Function.comp_apply,Function.comp_apply,C.eightCell_pos (by omega),C.eightCell_pos (by omega)] at h
    exact h

def eightTailPattern (m : ℕ → Bool) (b : Bool) :=
  m (C.n-1) = (!b) ∧ ∀ i < 8, m (C.n+i) = Ring.alt b i

theorem eightAlt_pattern (b : Bool) : C.eightTailPattern (Ring.alt b) b := by
  have := C.parity.inside
  have := C.parity.even
  constructor
  · simp [Ring.alt,show (C.n-1)%2 ≠ 0 by omega]
  · intro i _; simp [Ring.alt,show (C.n+i)%2 = i%2 by omega]

theorem eightOld_pattern {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+8) C.l (C.l+6) j c m) (hj : j < C.n) :
    ChordParity.Exit C.n C.l (C.l+6) j c m ∧ C.eightTailPattern m true := by
  have := C.parity.inside
  have := C.parity.even
  have := C.parity.right
  have hp : ChordParity.Layout (C.n+8) C.l (C.l+6) :=
    ⟨by omega,C.parity.left,C.parity.right,C.parity.ordered,by omega⟩
  rw [ChordParity.active_iff hp] at he
  rw [ChordParity.active_iff C.parity]
  cases c
  · change 0 < j ∧ j < C.n+8 ∧ j ≠ C.l ∧ j ≠ C.l+6 ∧ j%2 = 1 ∧ _ at he
    obtain ⟨h₁,_,h₂,h₃,ho,h⟩ := he
    refine ⟨⟨h₁,hj,h₂,h₃,ho,fun i hi => h i (by omega)⟩,?_,?_⟩
    · rw [h _ (by omega),Ring.forced,ite_eq_right (by omega),Ring.alt,ite_eq_left (by omega)]; rfl
    · intro i hi
      rw [h _ (by omega),Ring.forced,ite_eq_right (by omega)]
      unfold Ring.alt; split_ifs <;> first | rfl | omega
  · change C.l < j ∧ j < C.l+6 ∧ j%2 = 0 ∧ _ at he
    obtain ⟨hl,hr,ho,h⟩ := he
    refine ⟨⟨hl,hr,ho,fun i hi => h i (by omega)⟩,?_,?_⟩
    · rw [h _ (by omega),ChordParity.fourForced,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),Ring.alt,ite_eq_left (by omega)]; rfl
    · intro i hi
      rw [h _ (by omega),ChordParity.fourForced,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)]
      unfold Ring.alt; split_ifs <;> first | rfl | omega

theorem eightShorten {m : ℕ → Bool} {b : Bool} (hm : C.eightTailPattern m b) (g : Color ℕ) :
    Respects ((C.eightGrow).cycle m) g ∧ Respects Eight.wires (g ∘ C.eightCell) ↔
    Respects (C.cycle m) (g ∘ C.eightEmbed) ∧
      Respects (signal 8 (!b)) (g ∘ C.eightCell) ∧
      ∀ i < 8, g (C.eightCell i) = g (C.eightCell (Eight.pick b i)) := by
  have he : Eight.sectionOK (fun i => m (C.n+i)) (g ∘ C.eightCell) ↔
      Eight.sectionOK (Ring.alt b) (g ∘ C.eightCell) := by
    apply forall_congr'; intro i; apply forall_congr'; intro hi
    simp only [hm.2 i (by omega)]
  have h := Eight.passive b (g ∘ C.eightCell) (g (C.pos (C.n-1)))
  rw [C.eightLonger,C.eightWhole,he,hm.1,hm.2 7 (by decide)]
  rw [Eight.internal] at h
  simp only [Function.comp_apply,eightCell_p,show Ring.alt b 7 = (!b) by rfl,
    Bool.not_eq_false'] at h ⊢
  tauto

theorem eightNew_pattern {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (he : ChordParity.Exit (C.n+8) C.l (C.l+6) j c m) (hj : C.n ≤ j) :
    ∃ k < 8, k%2 = 1 ∧ j = C.n+k ∧ c = false ∧
      (∀ i < C.n, m i = Ring.alt false i) ∧ ∀ i < 8, m (C.n+i) = Ring.forced k i := by
  have := C.parity.inside
  have := C.parity.even
  have hp : ChordParity.Layout (C.n+8) C.l (C.l+6) :=
    ⟨by omega,C.parity.left,C.parity.right,C.parity.ordered,by omega⟩
  rw [ChordParity.active_iff hp] at he
  cases c
  · change 0 < j ∧ j < C.n+8 ∧ j ≠ C.l ∧ j ≠ C.l+6 ∧ j%2 = 1 ∧ _ at he
    obtain ⟨_,hl,_,_,ho,h⟩ := he
    obtain ⟨k,rfl⟩ : ∃ k, j = C.n+k := ⟨j-C.n,by omega⟩
    refine ⟨k,by omega,by omega,rfl,rfl,?_,?_⟩
    · intro i hi; rw [h _ (by omega),Ring.forced,ite_eq_left (by omega)]
    · intro i hi
      rw [h _ (by omega)]
      simp [Ring.forced,Ring.alt,show C.n+i-(C.n+k) = i-k by omega,show (C.n+i)%2 = i%2 by omega]
  · have h : j < C.l+6 := he.2.1
    omega

theorem eightSignal_iff (b : Bool) (g : Color ℕ) :
    Respects (signal 8 b) (g ∘ C.eightCell) ↔ Respects (signal C.r b) g := by
  cases b <;> simp [signal,Respects,eightCell]

theorem eightPass (b : Bool) (g : Color ℕ) :
    Respects ((C.eightGrow).physical 0 false (Ring.alt b)) g ↔
      Respects (C.physical 0 false (Ring.alt b)) (g ∘ C.eightEmbed) ∧
      Respects (signal C.r (!b)) g ∧
      ∀ i < 8, g (C.eightCell i) = g (C.eightCell (Eight.pick b i)) := by
  have e : C.eightEmbed 0 = 0 := C.eightEmbed_pin C.many
  have ht := C.eightShorten (C.eightAlt_pattern b) g
  rw [C.eightSignal_iff] at ht
  have hz (f : Color ℕ) : Respects [] f := by simp [Respects]
  simp only [physical,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
    respects_append,chord,respects_cons,hz,and_true,Function.comp_apply,e,eightEmbed_pos]
  change ((Respects ((C.eightGrow).cycle (Ring.alt b)) g ∧
    g (C.pos C.l) = g (C.pos (C.l+6))) ∧ g 0 = g (C.pos 0) ∧ Respects (C.eightAppendBody) g) ↔ _
  rw [eightAppendBody,respects_append,Tape.rename_respects,Tape.rename_respects]
  have hr : C.eightEmbed C.r = C.pos 0 := C.eightEmbed_pos 0
  rw [hr]
  tauto

variable (S : ResponseSpec C)

def eightReadProjection (b : Bool) (i : ℕ) :=
  if i < C.n then S.project b i else
    let u := Eight.pick b (i-C.n)
    if u < 14 then C.r+(u-8) else S.project b 0

theorem eightRead_bound (b : Bool) (i : ℕ) (_hi : i < C.n+8) :
    C.eightReadProjection S b i < C.r+6 := by
  have hn := C.parity.inside
  have h := S.bound b 0 (by omega)
  unfold eightReadProjection
  split
  next h' => have := S.bound b i h'; omega
  dsimp only; split_ifs <;> omega

theorem eightProject_eq (g : Color ℕ) (b : Bool)
    (hp : ∀ i < C.n, g (C.pos i) = g (S.project b i)) (k : ℕ) (hk : k < 8) :
    g (C.eightReadProjection S b (C.n+k)) = g (C.eightCell (Eight.pick b k)) := by
  have hn := C.parity.inside
  have hb : 8 ≤ Eight.pick b k := (Eight.bound b ⟨k,hk⟩).1
  simp only [eightReadProjection,show ¬ C.n+k < C.n by omega,ite_false,Nat.add_sub_cancel_left,
    eightCell,ite_eq_right (not_lt.mpr hb)]
  split_ifs <;> first | rfl | exact (hp 0 (by omega)).symm

theorem eightResponse_iff (b : Bool) (g : Color ℕ) :
    Respects ((C.eightGrow).physical 0 false (Ring.alt b)) g ↔
      Respects (S.target b ++ signal C.r (!b)) g ∧
      ∀ i < C.n+8, g (C.pos i) = g (C.eightReadProjection S b i) := by
  rw [C.eightPass,S.realizes,respects_append]
  have update (i : ℕ) (hi : i < C.r) : (g ∘ C.eightEmbed) i = g i :=
    congrArg g (C.eightEmbed_pin hi)
  constructor
  · rintro ⟨⟨ht,hp⟩,hs,hl⟩
    have ha (i : ℕ) (hi : i < C.n) : g (C.pos i) = g (S.project b i) := by
      have h := hp i hi
      rw [update _ (S.bound b i hi),Function.comp_apply,C.eightEmbed_pos] at h
      exact h
    refine ⟨⟨(respects_congr (fun _ h => update _ (S.terminal _ _ h))).mp ht,hs⟩,?_⟩
    intro i hi
    by_cases ho : i < C.n
    · rw [eightReadProjection,ite_eq_left ho]; exact ha i ho
    obtain ⟨k,rfl⟩ : ∃ k, i = C.n+k := ⟨i-C.n,by omega⟩
    have hk : k < 8 := by omega
    rw [C.eightProject_eq S g b ha k hk,← C.eightCell_pos hk]; exact hl k hk
  · rintro ⟨⟨ht,hs⟩,hp⟩
    have ha (i : ℕ) (hi : i < C.n) : g (C.pos i) = g (S.project b i) := by
      simpa only [eightReadProjection,ite_eq_left hi] using hp i (by omega)
    have hl (k : ℕ) (hk : k < 8) : g (C.eightCell k) = g (C.eightCell (Eight.pick b k)) := by
      rw [C.eightCell_pos hk,hp _ (by omega),C.eightProject_eq S g b ha k hk]
    refine ⟨⟨(respects_congr (fun _ h => update _ (S.terminal _ _ h))).mpr ht,?_⟩,hs,hl⟩
    intro i hi
    rw [update _ (S.bound b i hi),Function.comp_apply,C.eightEmbed_pos,ha i hi]

def eightGrowResponse : ResponseSpec (C.eightGrow) where
  target b := S.target b ++ signal C.r (!b)
  project := C.eightReadProjection S
  bound := C.eightRead_bound S
  terminal b i hi := by
    change i < C.r+6
    rw [ends_append,List.mem_append] at hi
    rcases hi with ht|hs
    · have := S.terminal b i ht; omega
    · cases b <;> simp [signal,ends] at hs <;> omega
  realizes := C.eightResponse_iff S

end SmithOdd.Hub.ChordRing
