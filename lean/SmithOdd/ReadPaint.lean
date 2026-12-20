module
public import SmithOdd.ReadPassive

/-! Paste colors on the old board and the newly wired read. In an
active row only wire ends, never cycle vertices, move to the hub. -/
@[expose] public section
namespace SmithOdd.Hub.ChordRing
open Network Pairing

variable (C : ChordRing)

variable (rev : Bool) (wide : 1 < C.r)

def paste (f t : Color ℕ) (u : ℕ) :=
  if u < C.r then (if u = 1 then t 30 else f u)
  else if u < C.r+6 then t (24+(u-C.r))
  else if u < C.pos C.n then f (u-6) else t (u-C.pos C.n)

variable (f t : Color ℕ)

theorem paste_pin {i : ℕ} (hi : i < C.r) :
    C.paste f t i = if i = 1 then t 30 else f i := ite_eq_left hi

@[simp] theorem paste_zero : C.paste f t 0 = f 0 := by rw [C.paste_pin f t C.many]; rfl

theorem paste_read {i : ℕ} (hi : i < 6) :
    C.paste f t (C.r+i) = t (24+i) := by
  rw [paste,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem paste_pos {i : ℕ} (hi : i < C.n) : C.paste f t (C.pos i) = f (C.r+i) := by
  unfold paste pos; split_ifs <;> first | omega | congr 1; omega

theorem paste_cell (hw : 1 < C.r) {i : ℕ} (hi : i < 31) :
    C.paste f t (C.cell i) = t i := by
  by_cases h : i < 24
  · rw [C.cell_pos h]; unfold paste pos
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    congr 1; omega
  by_cases hl : i < 30
  · obtain ⟨k,rfl⟩ : ∃ k, i = 24+k := ⟨i-24,by omega⟩
    rw [C.cell_pin (by omega),C.paste_read _ _ (by omega)]
  · obtain rfl : i = 30 := by omega
    rw [C.cell_d,C.paste_pin f t hw]; rfl

theorem body_bound {i : ℕ} (hi : i ∈ ends C.body) : 0 < i ∧ i < C.r+C.n := by
  have hm := C.cover.mem_iff.mp (List.mem_append_right _ hi)
  rcases List.mem_append.mp hm with h|h
  · have := positive_mem.mp h; omega
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have := positive_mem.mp hk; omega

theorem active_iff (j : ℕ) (hj : j ≠ 0) (c : Bool) (m : ℕ → Bool) :
    Respects (C.physical j c m) f ↔ Respects (C.cycle m) f ∧
      (c = false → f (C.r+C.l) = f (C.r+(C.l+6))) ∧ Respects C.body (f ∘ C.redirect j) := by
  cases c <;> simp [physical,chord,hj,Tape.rename_respects,respects_cons]

theorem active_grow (j : ℕ) (hj : j ≠ 0) (c : Bool) (m : ℕ → Bool) (g : Color ℕ) :
    Respects ((C.grow rev wide).physical j c m) g ↔ Respects ((C.grow rev wide).cycle m) g ∧
      (c = false → g (C.pos C.l) = g (C.pos (C.l+6))) ∧
      Respects C.body ((g ∘ (C.grow rev wide).redirect j) ∘ C.embed) ∧
      Respects (ReadCell.wires rev) ((g ∘ (C.grow rev wide).redirect j) ∘ C.cell) := by
  rw [active_iff _ _ _ hj]
  change _ ∧ _ ∧ Respects (C.appendBody rev) _ ↔ _
  rw [appendBody,respects_append,Tape.rename_respects,Tape.rename_respects]
  rfl

theorem on_cell {j i : ℕ} (hj : j < C.n+24) (hi : i < 31) :
    ((C.paste f t ∘ (C.grow rev wide).redirect j) ∘ C.cell) i =
      if C.n+i = j then f 0 else t i := by
  have hh : C.cell i = C.pos j ↔ C.n+i = j := by
    have := C.many
    unfold cell pos; split_ifs <;> omega
  change C.paste f t (if C.cell i == C.pos j then 0 else C.cell i) = _
  simp only [beq_iff_eq,hh]
  split
  · exact C.paste_zero f t
  · exact C.paste_cell f t wide hi

theorem on_old {j i : ℕ} (hj : j < C.n+24) (hi : i ∈ ends C.body) :
    ((C.paste f t ∘ (C.grow rev wide).redirect j) ∘ C.embed) i =
      if i = 1 then (if C.n+3 = j then f 0 else t 3)
      else if i = C.r+j then f 0 else f i := by
  by_cases h : i = 1
  · subst i; rw [Function.comp_apply,C.embed_pin wide,ite_eq_left rfl]
    exact C.on_cell rev wide f t (i := 3) hj (by decide)
  rw [ite_eq_right h]
  change C.paste f t (if C.embed i == C.pos j then 0 else C.embed i) = _
  by_cases hu : i < C.r
  · rw [C.embed_pin hu,ite_eq_right h,ite_eq_right (by simp [pos,show i ≠ C.r+6+j by omega]),
      C.paste_pin f t hu,ite_eq_right h,ite_eq_right (by omega)]
  · have := C.body_bound hi
    obtain ⟨l,rfl⟩ : ∃ l, i = C.r+l := ⟨i-C.r,by omega⟩
    rw [C.embed_pos]
    have he : C.pos l = C.pos j ↔ l = j := by unfold pos; omega
    simp only [beq_iff_eq,he,Nat.add_right_inj]
    split
    · exact C.paste_zero f t
    · exact C.paste_pos f t (by omega)

end SmithOdd.Hub.ChordRing
