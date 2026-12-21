module
public import SmithOdd.ReadArc

/-! The passive interface after one read. The projection records
a terminal for every cycle position, including all new positions. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

variable (rev : Bool) (wide : 1 < C.r)

theorem signal_iff (b : Bool) (g : Color ℕ) :
    Respects (signal 24 b) (g ∘ C.cell) ↔ Respects (signal C.r b) g := by
  cases b <;> simp [signal,Respects,cell]

theorem pass (b : Bool) (g : Color ℕ) :
    Respects ((C.grow rev wide).physical 0 false (Ring.alt b)) g ↔
      Respects (C.physical 0 false (Ring.alt b)) (g ∘ C.embed) ∧
      g (C.cell 3) = g 1 ∧ Respects (signal C.r (!b)) g ∧
      ∀ i < 24, g (C.cell i) = g (C.cell (ReadCell.pick rev b i)) := by
  have e : C.embed 0 = 0 := by rw [C.embed_pin C.many]; rfl
  have ht := C.shorten rev wide (C.alt_pattern b) g
  rw [C.signal_iff] at ht
  have hz (f : Color ℕ) : Respects [] f := by simp [Respects]
  simp only [physical,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
    respects_append,chord,respects_cons,hz,and_true,Function.comp_apply,e,embed_pos]
  change ((Respects ((C.grow rev wide).cycle (Ring.alt b)) g ∧
    g (C.pos C.l) = g (C.pos (C.l+6))) ∧ g 0 = g (C.pos 0) ∧ Respects (C.appendBody rev) g) ↔ _
  rw [appendBody,respects_append,Tape.rename_respects,Tape.rename_respects]
  have hr : C.embed C.r = C.pos 0 := C.embed_pos 0
  rw [hr]
  tauto

variable (S : ResponseSpec C)

def readProjection (b : Bool) (i : ℕ) :=
  if i < C.n then S.project b i else
    let u := ReadCell.pick rev b (i-C.n)
    if u < 30 then C.r+(u-24) else if u = 30 then 1 else S.project b 0

theorem read_bound (b : Bool) (i : ℕ) (_hi : i < C.n+24) :
    C.readProjection rev S b i < C.r+6 := by
  have hn := C.parity.inside
  have h := S.bound b 0 (by omega)
  unfold readProjection
  split
  next h' => have := S.bound b i h'; omega
  dsimp only; split_ifs <;> omega

theorem project_eq (g : Color ℕ) (b : Bool)
    (hp : ∀ i < C.n, g (C.pos i) = g (S.project b i)) (k : ℕ) (hk : k < 24) :
    g (C.readProjection rev S b (C.n+k)) = g (C.cell (ReadCell.pick rev b k)) := by
  have hn := C.parity.inside
  have hb : 24 ≤ ReadCell.pick rev b k := (ReadCell.bound rev b ⟨k,hk⟩).1
  simp only [readProjection,show ¬ C.n+k < C.n by omega,ite_false,Nat.add_sub_cancel_left,
    cell,ite_eq_right (not_lt.mpr hb)]
  split_ifs <;> first | rfl | exact (hp 0 (by omega)).symm

theorem response_iff (b : Bool) (g : Color ℕ) :
    Respects ((C.grow rev wide).physical 0 false (Ring.alt b)) g ↔
      Respects (S.target b ++ signal C.r (!b)) g ∧
      ∀ i < C.n+24, g (C.pos i) = g (C.readProjection rev S b i) := by
  rw [C.pass rev wide,S.realizes,respects_append]
  have update (he : g (C.cell 3) = g 1) (i : ℕ) (hi : i < C.r) : (g ∘ C.embed) i = g i := by
    rw [Function.comp_apply,C.embed_pin hi]; split
    · subst i; exact he
    rfl
  constructor
  · rintro ⟨⟨ht,hp⟩,he,hs,hl⟩
    have ha (i : ℕ) (hi : i < C.n) : g (C.pos i) = g (S.project b i) := by
      have h := hp i hi
      rw [update he _ (S.bound b i hi),Function.comp_apply,C.embed_pos] at h
      exact h
    refine ⟨⟨(respects_congr (fun _ h => update he _ (S.terminal _ _ h))).mp ht,hs⟩,?_⟩
    intro i hi
    by_cases ho : i < C.n
    · rw [readProjection,ite_eq_left ho]; exact ha i ho
    obtain ⟨k,rfl⟩ : ∃ k, i = C.n+k := ⟨i-C.n,by omega⟩
    have hk : k < 24 := by omega
    rw [C.project_eq rev S g b ha k hk,← C.cell_pos hk]; exact hl k hk
  · rintro ⟨⟨ht,hs⟩,hp⟩
    have ha (i : ℕ) (hi : i < C.n) : g (C.pos i) = g (S.project b i) := by
      simpa only [readProjection,ite_eq_left hi] using hp i (by omega)
    have hl (k : ℕ) (hk : k < 24) : g (C.cell k) = g (C.cell (ReadCell.pick rev b k)) := by
      rw [C.cell_pos hk,hp _ (by omega),C.project_eq rev S g b ha k hk]
    have he := hl 3 (by decide)
    rw [show ReadCell.pick rev b 3 = 30 by cases rev <;> cases b <;> rfl,C.cell_d] at he
    refine ⟨⟨(respects_congr (fun _ h => update he _ (S.terminal _ _ h))).mpr ht,?_⟩,he,hs,hl⟩
    intro i hi
    rw [update he _ (S.bound b i hi),Function.comp_apply,C.embed_pos,ha i hi]

def growResponse : ResponseSpec (C.grow rev wide) where
  target b := S.target b ++ signal C.r (!b)
  project := C.readProjection rev S
  bound := C.read_bound rev S
  terminal b i hi := by
    change i < C.r+6
    rw [ends_append,List.mem_append] at hi
    rcases hi with ht|hs
    · have := S.terminal b i ht; omega
    · cases b <;> simp [signal,ends] at hs <;> omega
  realizes := C.response_iff rev wide S

end SmithOdd.Hub.ChordRing
