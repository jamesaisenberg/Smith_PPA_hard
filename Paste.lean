module

public import BlocksOpen

@[expose] public section
/-! Paste the pieces by dense physical address. At an ordinary writer
the return starts at 31. The Y visit instead uses the shared signal,
which takes its input from contact 25 of the exterior. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape
variable {M : Networks} {z : Known} {i j k : ℕ} {w h C v f d : Color ℕ}
  {s : Schedule.Bank} {r : Bool}

def returnBit (M : Networks) (z : Known) (i : ℕ) (w : Color ℕ) :=
  if i = y M z then w 25 else w 31

def rim (M : Networks) (z : Known) (i : ℕ) (C w : Color ℕ) (k : ℕ) :=
  if k = offset M z i ∨ k = offset M z i + 26 then returnBit M z i w else C k

def body (M : Networks) (z : Known) (i : ℕ) (w : Color ℕ) (k : ℕ) :=
  if k = 24 then returnBit M z i w else w k

def fill (M : Networks) (z : Known) (i : ℕ) (C w : Color ℕ) (F : ℕ → Color ℕ) (k : ℕ) :=
  let j := (keys M z).getD ((k-2)/26) 0
  if k = 0 ∨ Slots.span M z - 1 ≤ k then w 0
  else if k = 1 then rim M z i C w 2
  else if (k-2)%26 = 0 then rim M z i C w k
  else if (k-2)%26 = 25 then rim M z i C w (k+1)
  else if j = owner M z i then body M z i w (k-offset M z i) else F j k

structure Pieces (M : Networks) (z : Known) (i : ℕ) (C w : Color ℕ)
    (F : ℕ → Color ℕ) (f : Color ℕ) : Prop where
  zero : f 0 = w 0
  one : f 1 = rim M z i C w 2
  last : f (Slots.span M z-1) = w 0
  endAt : f (Slots.span M z-2) = rim M z i C w (Slots.span M z-2)
  left : ∀ j ∈ keys M z, f (Slots.left M z j) = rim M z i C w (Slots.left M z j)
  right : ∀ j ∈ keys M z, f (Slots.right M z j) = rim M z i C w (Slots.right M z j)
  pad : ∀ j ∈ keys M z, f (Slots.left M z j+25) = rim M z i C w (Slots.right M z j)
  main : ∀ k, 0 < k → k ≤ 24 → f (offset M z i+k) = body M z i w k
  rest : ∀ j ∈ keys M z, j ≠ owner M z i → ∀ k, Slots.left M z j < k →
    k ≤ Slots.left M z j+24 → f k = F j k

theorem pieces (hi : i ∈ ids M z) (C w : Color ℕ) (F : ℕ → Color ℕ) :
    Pieces M z i C w F (fill M z i C w F) := by
  have hb := span_big M z
  have hr (k : ℕ) (h1 : 1 < k) (h2 : k ≤ Slots.span M z - 2) (h3 : (k-2)%26 = 0) :
      fill M z i C w F k = rim M z i C w k := by
    simp [fill,show k ≠ 0 by omega,show ¬ Slots.span M z - 1 ≤ k by omega,show k ≠ 1 by omega,h3]
  have hh (j : ℕ) (hj : j ∈ keys M z) (k : ℕ) (h1 : Slots.left M z j < k)
      (h2 : k ≤ Slots.left M z j+24) :
      fill M z i C w F k = if j = owner M z i then body M z i w (k-offset M z i) else F j k := by
    have h3 := Slots.right_bound hj
    unfold Slots.right Slots.left at h1 h2 h3
    have hx : (keys M z).getD ((k-2)/26) 0 = j := by
      rw [List.getD_eq_getElem?_getD,show (k-2)/26 = Slots.addr M z j by omega]
      exact congrArg (fun b => Option.getD b 0) (List.getElem?_idxOf hj)
    rw [List.getD_eq_getElem?_getD] at hx
    simp [fill,hx,show k ≠ 0 by omega,show ¬ Slots.span M z - 1 ≤ k by omega,
      show k ≠ 1 by omega,show (k-2)%26 ≠ 0 by omega,show (k-2)%26 ≠ 25 by omega]
  refine ⟨rfl,by simp [fill,show ¬ Slots.span M z-1 ≤ 1 by omega],by simp [fill],hr _ (by omega)
    le_rfl (by unfold Slots.span; omega),?_,?_,?_,?_,?_⟩
  · intro j hj
    have hh := Slots.right_bound hj
    apply hr _ (Slots.left_pos ..) _ (by unfold Slots.left; omega)
    unfold Slots.right at hh; omega
  · intro j hj
    exact hr _ (by unfold Slots.right; omega) (Slots.right_bound hj)
      (by unfold Slots.right Slots.left; omega)
  · intro j hj
    have hh := Slots.right_bound hj
    unfold Slots.right Slots.left at hh ⊢
    generalize hx : 2+26*Slots.addr M z j = x
    simp [fill,show ¬ Slots.span M z - 1 ≤ x+25 by omega,show (x+23)%26 = 25 by omega]
  · intro k h1 h2
    rw [hh _ (owner_domain M z hi) _ (by unfold offset; omega) (by unfold offset; omega),
      ite_eq_left rfl,Nat.add_sub_cancel_left]
  · intro j hj hn k h1 h2
    rw [hh _ hj _ h1 h2,ite_eq_right hn]

variable {F D : ℕ → Color ℕ}
theorem off_paste (hf : Pieces M z i C w F f) (hd : Pieces M z i C w D d)
    (hbeyond : ∀ k ≥ Slots.span M z, f k = d k)
    (hs : ∀ j ∈ keys M z, j ≠ owner M z i → Sector M z i s C v w h j (F j) (D j)) :
    agreesOff f d ∧ (i ≠ y M z → f = d) := by
  have hh (k : ℕ) (hn : i ≠ y M z ∨ (k ≠ 30 ∧ k ≠ 32 ∧ k ≠ 34)) : d k = f k := by
    have hl := Slots.line M z v
    have hb := hl.width
    by_cases hk : k ≥ Slots.span M z
    · exact (hbeyond k hk).symm
    by_cases h0 : k = 0 ∨ k = 1 ∨ k = Slots.span M z-2 ∨ k = Slots.span M z-1
    · rcases h0 with rfl|rfl|rfl|rfl <;> simp [hf.zero,hd.zero,hf.one,hd.one,hf.endAt,hd.endAt,hf.last,hd.last]
    obtain ⟨j,hj,h1,h2⟩ := hl.cover k (by omega) (by omega)
    change Slots.left M z j ≤ k at h1
    change k < Slots.left M z j + 26 at h2
    by_cases hx : k = Slots.left M z j
    · rw [hx,hd.left _ hj,hf.left _ hj]
    by_cases hx' : k = Slots.left M z j+25
    · rw [hx',hd.pad _ hj,hf.pad _ hj]
    by_cases ho : j = owner M z i
    · subst j
      change offset M z i ≤ k at h1
      unfold offset at *
      rw [←Nat.add_sub_of_le h1]
      exact (hd.main _ (by omega) (by omega)).trans
        (hf.main _ (by omega) (by omega)).symm
    rw [hd.rest _ hj ho k (by omega) (by omega),hf.rest _ hj ho k (by omega) (by omega)]
    rcases hn with hn|⟨h1,h2,h3⟩
    · rw [(hs _ hj ho).fixed hn]
    exact (hs _ hj ho).off k h1 h2 h3
  exact ⟨fun k h1 h2 h3 => hh k (.inr ⟨h1,h2,h3⟩),fun hi => funext fun k => (hh k (.inl hi)).symm⟩
end SmithOdd.Short.Geometry
