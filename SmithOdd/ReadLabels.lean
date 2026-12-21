module
public import SmithOdd.ReadRow

/-! Color the old labels twice, first with the three pairs restored and
then with the six terminals free. Only the root outputs change. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing
variable {M : Memory} (P : ReadPlan M)

structure Paint (g t : Color ℕ) (z : ℕ → Color ℕ) (o f : Color ℕ) : Prop where
  zero : f 0 = g 0
  root : ∀ u < (M.word 0).size, f (M.scheme.shape.board.pos 0 u) =
    if u = P.y then g 0 else t u
  child : ∀ j ∈ M.children, ∀ u < (M.word j).size, f (M.scheme.shape.board.pos j u) = z j u
  data : ∀ u, f (Scheme.data u) = g u
  out : ∀ u, f (Scheme.out u) = o u
  proxy : ∀ u, f (Scheme.proxy u) = t u
  dummy : ∀ u, f (Scheme.dummy u) = t u

theorem cap_out (i : ℕ) : P.cap i = Scheme.out (P.offset+30+i) := by
  simp [cap,Scheme.name]

theorem free {u : ℕ} (h : u ∈ ends P.remaining) : u ∉ ends P.K := by
  have hp : (ends M.scheme.reference.wires).Perm
      (ends (M.scheme.piece P.y ++ (P.K ++ P.remaining))) := P.site.assembly.before.flatMap_right _
  rw [ends_append,ends_append] at hp
  have hd := hp.nodup_iff.mp M.scheme.reference.layout.distinct
  rw [List.nodup_append,List.nodup_append] at hd
  exact fun hk => hd.2.1.2.2 _ hk _ h rfl

theorem cap_mem {u : ℕ} (h : u ∈ ends (Word.reservedAt P.offset)) : Scheme.out u ∈ ends P.K := by
  simp [Word.reservedAt,SelectorBlock.Ownership.reserved,Tape.rename,
    SelectorBlock.Interval.shift,ends] at h
  simp [K,ReadChain.reserved,ends,P.cap_out,Scheme.out,Nat.add_assoc]
  omega

theorem paint (g t : Color ℕ) (z : ℕ → Color ℕ) :
    ∃ f f', P.Paint g t z g f ∧ P.Paint g t z (P.muted g) f' ∧
      ∀ u ∈ ends P.remaining, f u = f' u := by
  let B := M.scheme.shape.board
  obtain ⟨l,h0,hp⟩ := B.realize (g 0) (fun j i =>
    if j = 0 then (if i = P.y then g 0 else t i) else z j i)
  let F (o : Color ℕ) (x : ℕ) := if x%2 = 0 then l x else if x%8 = 1 then o (x/8)
    else if x%8 = 3 then g (x/8) else t (x/8)
  have aux (o : Color ℕ) : P.Paint g t z o (F o) := by
    have hs (j : ℕ) (hj : j ∈ B.rings) (u : ℕ) (hu : u < B.size j) :
        F o (B.pos j u) = l (B.pos j u) := ite_eq_left (B.even_label (B.pos_mem hj hu))
    constructor
    · exact h0
    · intro u hu
      exact (hs 0 B.root _ hu).trans (hp _ B.root _ hu)
    · intro j hj u hu
      rw [hs j (B.child hj) _ hu,hp j (B.child hj) _ hu,ite_eq_right (B.child_ne hj)]
    · intro u
      by_cases he : u = 0
      · subst u; exact h0
      unfold Scheme.data F
      rw [ite_eq_right he]
      split_ifs <;> first | omega | congr 1; omega
    · intro u; unfold Scheme.out F; split_ifs <;> first | omega | congr 1; omega
    · intro u; unfold Scheme.proxy F; split_ifs <;> first | omega | congr 1; omega
    · intro u; unfold Scheme.dummy F; split_ifs <;> first | omega | congr 1; omega
  refine ⟨_,_,aux g,aux (P.muted g),?_⟩
  intro u hu
  have hn (h : u%8 = 1) : u/8 ∉ ends (Word.reservedAt P.offset) := by
    intro h'
    have he : Scheme.out (u/8) = u := by unfold Scheme.out; omega
    exact P.free hu (he ▸ P.cap_mem h')
  unfold F muted
  split_ifs <;> first | rfl | exact (hn (by assumption) (by assumption)).elim


namespace Paint
variable {P} {g t f o : Color ℕ} {z : ℕ → Color ℕ} (H : P.Paint g t z o f)
include H

theorem location (u : ℕ) (hu : u < (M.word 0).size) : f (M.scheme.loc 0 u) = t u := by
  by_cases h : u ∈ M.scheme.children
  · rw [M.scheme.root_loc h,H.proxy]
  rw [Scheme.loc,ite_eq_right (by tauto),H.root u hu,ite_eq_right (show u ≠ P.y by
    rintro rfl; exact h P.child)]

theorem name {i : ℕ} (hi : i ∈ M.children) (hn : i ≠ P.y) :
    f ∘ M.scheme.name i = source M i g t := by
  funext u
  have h0 := M.scheme.child_ne hi
  simp only [Function.comp_apply,Scheme.name,Board.parent,ite_eq_right h0,source]
  split_ifs <;> first | omega | exact H.dummy _ | exact H.data _ |
    rw [H.root _ (M.scheme.shape.bound _ hi),ite_eq_right hn]

theorem fixed (hg : Respects M.fixed g) : Respects M.scheme.build.fixed f := by
  change Respects (Tape.rename Scheme.data M.fixed) f
  rw [Tape.rename_respects,show f ∘ Scheme.data = g from funext H.data]
  exact hg

omit H in
theorem bridges (H : P.Paint g t z g f) : Respects M.scheme.build.bridges f := by
  intro e he
  rcases List.mem_append.mp he with h|h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> simp [H.data,H.out,H.proxy,H.dummy]

theorem visible {q : Bool} (h : t P.y = q)
    (hc : ∀ x, M.scheme.reference.Outside P.y x → f x = f 0) : M.Uniform g q := by
  constructor
  · intro u hu
    have hb : u < (M.word 0).n := by rwa [M.root_word]
    exact (H.data u).symm.trans ((hc _ (M.scheme.base_outside (M.scheme.data_base hb))).trans H.zero)
  · have hb : Scheme.dummy P.y ∈ M.scheme.build.base :=
      (M.scheme.base_mem _).mpr (.inr (.inr ⟨_,P.child,.inr rfl⟩))
    rw [← h,← H.dummy,hc _ (M.scheme.base_outside hb),H.zero]

omit H in
theorem contacts (H : P.Paint g t z g f) {q : Bool} (h : t P.y = q) (i : ℕ) :
    f (P.pins i) = P.pinsAt g q i := by
  have he (u : ℕ) : f (M.scheme.name P.y u) = M.colors P.y g q u := by
    simp only [Scheme.name,Board.parent,ite_eq_right P.ne,Memory.colors]
    split_ifs
    · rw [H.root _ (M.scheme.shape.bound _ P.child),ite_eq_left rfl]
    · rw [H.dummy,h]
    · exact H.data _
  unfold pins ReadChain.pin pinsAt
  split_ifs <;> first | exact he _ | rw [P.cap_out,H.out]

end Paint

end SmithOdd.Hub.ReadPlan
