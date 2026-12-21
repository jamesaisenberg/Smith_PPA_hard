import Skeleton

/-! Relate the program wires to the path with its gap. In the passive
case the child supplies the missing equality at each marker. In the
active case a single marker is instead attached to terminal 1. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected OddPath
open _root_.SmithOdd.Tape (weave Fixed)

def program (M : Networks) (z : Known) (f g : Color ℕ) :=
  Fixed 0 (Pairing.target (Slots.commands M z)) (stateAt (Slots.input M z) (Slots.commands M z))
    (L M z) f g

theorem word_iff (W P : Pairing.Wiring) (q : ℕ → ℕ) (last : ℕ) (t : Color ℕ) :
    Respects (word W P q last) t ↔ t 0 = t 1 ∧ t last = t (contact 0) ∧
    Fixed 0 (Pairing.target P) (stateAt W P) P.length (t ∘ contact) (t ∘ q) := by
  have he : _root_.SmithOdd.Tape.body (t ∘ fun j => q (j-2)) = t ∘ q := by
    funext i
    simp [_root_.SmithOdd.Tape.body]
  rw [word,respects_cons,respects_cons,_root_.SmithOdd.Tape.weave_iff,he]

namespace Frame
variable {F : Frame} {a : ℕ} {v : Move} {u t : Color ℕ}
def Attached (F : Frame) (a : ℕ) (u t : Color ℕ) :=
  ∀ x ∈ F.ends, t x = u (F.redirect a x)

theorem Hole.atStart (_hv : F.Hole a v) (hat : F.Attached a u t) : t 0 = u 0 := by
  have h0 : 0 ∈ F.ends := (F.mem_ends _).mpr (.inr (.inr ⟨List.mem_cons_self,by
    rintro ⟨_,_,h|h⟩ <;> exact F.B.pos_ne _ _ h.symm⟩))
  rw [hat _ h0,redirect,F.normal F.B.zero_core,ite_self]

theorem path_end (F : Frame) (u : Color ℕ) :
    F.path u (F.B.size 0) = u F.last := by
  simp [path,(F.B.zero_lt F.B.root).ne',row,last,endSlot]

theorem Hole.redir_root (hv : F.Hole a v) (hr : v.ring = 0)
    {i : ℕ} (hi : i < F.B.size 0) :
    F.B.pos 0 i = a ↔ i+1 = position v ∧ a ≠ 1 := by
  have hm := F.B.pos_mem F.B.root hi
  by_cases ha : a = 1
  · have hn : F.B.pos 0 i ≠ 1 := fun h => F.one_out (h ▸ hm)
    simp [ha,hn]
  have hk := hv.free.2.1
  rw [hr] at hk
  rw [and_iff_left ha,hv.root_port hr ha,position]
  by_cases hz : v.slot = 0
  · simp [hz,F.B.pos_ne]
  simp [hz,F.B.pos_eq F.B.root hi F.B.root hk]

theorem Hole.root_ends (hv : F.Hole a v) (hr : v.ring = 0)
    (hat : F.Attached a u t) (hf : a = 1 → position v = F.B.size 0) :
    t 1 = (if position v = F.B.size 0 ∧ decide (a = 1) then u 0 else u F.last) ∧
    t F.last = (if position v = F.B.size 0 ∧ !decide (a = 1) then u 0 else u F.last) := by
  have h1 := hat 1 ((F.mem_ends _).mpr (.inl rfl))
  have h2 := hat F.last ((F.mem_ends _).mpr (.inr (.inr ⟨F.last_free,F.root_clear F.end_lt⟩)))
  have he : F.last = a ↔ position v = F.B.size 0 ∧ a ≠ 1 := by
    rw [last,hv.redir_root hr F.end_lt,endSlot,Nat.sub_add_cancel (F.B.zero_lt F.B.root),eq_comm]
  rw [h1,h2,redirect,redirect,F.normal F.last_mem]
  simp only [atCore,decide_eq_true_eq]
  split_ifs <;> grind

theorem root_mem {i : ℕ} (hi : i < F.B.size 0) (hm : i ∉ F.B.children) :
    F.B.pos 0 i ∈ F.ends := by
  by_cases h : i = 0
  · subst i; exact (F.mem_ends _).mpr (.inr (.inl rfl))
  exact (F.mem_ends _).mpr (.inr (.inr ⟨(F.B.pos_free F.B.root hi).mpr
    ⟨h,fun he => hm he.2⟩,F.root_clear hi⟩))

theorem Hole.root_route (hv : F.Hole a v) (hr : v.ring = 0)
    (hat : F.Attached a u t) (hc : ∀ i ∈ F.B.children, t (F.B.pos 0 i) = F.row u 0 i)
    {i : ℕ} (hi : i < F.B.size 0 - 1) :
    t (F.B.pos 0 i) = if i+1 = position v then u 0 else F.row u 0 i := by
  have hk : i < F.B.size 0 := by omega
  by_cases hh : i ∈ F.B.children
  · have hn : i+1 ≠ position v := by
      intro he
      unfold position at he
      split at he
      · omega
      · exact hv.free.2.2.2 hr ((Nat.succ.inj he) ▸ hh)
    rw [hc _ hh,ite_eq_right hn]
  rw [hat _ (root_mem hk hh),redirect,F.normal (F.B.pos_mem F.B.root hk)]
  by_cases ha : a = 1
  · have hn : F.B.pos 0 i ≠ a := by
      intro he; exact (hv.redir_root hr hk).mp he |>.2 ha
    have he := hv.label
    rw [ha,atCore,ite_eq_left rfl,Move.label,hr] at he
    split at he
    · exact (F.B.pos_ne _ _ he.symm).elim
    have hlt := hv.free.2.1
    rw [hr] at hlt
    have eq := ((F.B.pos_eq F.B.root hlt F.B.root F.end_lt).mp he).2
    unfold endSlot at eq
    have hx : i+1 ≠ position v := by unfold position; split <;> omega
    rw [ite_eq_right hx,ite_eq_right hn]; rfl
  simp only [hv.redir_root hr hk,and_iff_left ha]
  split <;> rfl

end Frame

variable {M : Networks} {z : Known} {a : ℕ} {v : Move} {u t : Color ℕ}

theorem loom_iff (M : Networks) (z : Known) (t : Color ℕ) :
    Respects (loom M z) t ↔ t 0 = t 1 ∧ t (frame M z).last = t (contact 0) ∧
    program M z (t ∘ contact) (t ∘ (board M z).pos 0) := word_iff ..

theorem routed (hv : (frame M z).Hole a v) (hr : v.ring = 0)
    (hat : (frame M z).Attached a u t)
    (hc : ∀ i ∈ (board M z).children, t ((board M z).pos 0 i) = (frame M z).row u 0 i)
    (hl : (frame M z).LineAt (position v) u)
    (hw : Respects (loom M z) t) :
    Routed (L M z) (position v) (decide (a = 1)) (t (contact 0))
      (t ∘ (board M z).pos 0) ((frame M z).path u) := by
  obtain ⟨hs,he,_⟩ := (loom_iff M z t).mp hw
  obtain ⟨h1,h2⟩ := hv.root_ends hr hat (far M z hv hr)
  have hp : (frame M z).path u (T (L M z)) = u (frame M z).last :=
    (frame M z).path_end u
  refine ⟨?_,?_,fun i hi => ?_,hl⟩
  · rw [hp,Frame.path_zero]
    exact (hv.atStart hat).symm.trans (hs.trans h1)
  · rw [hp,Frame.path_zero,← he]
    exact h2
  · apply hv.root_route hr hat hc
    change i < 2*L M z+2-1
    omega

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.routed
