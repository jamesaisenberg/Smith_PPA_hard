module
public import SmithOdd.ReadSite

/-! The test on the abstract root matching at the hidden command.
At a passive child the entry and dummy may have any common color.
Each of its six-contact reads is independent of that color. -/
@[expose] public section
namespace SmithOdd.Hub.ReadPlan
open Network Pairing
variable {M : Memory} (P : ReadPlan M)

def k := (P.y-3)/2

theorem marker : P.k < M.root.cmds.length ∧ P.y = 2*P.k+3 := by
  obtain ⟨i,hi,he⟩ := M.hidden _ P.child
  unfold k
  omega

structure Row (b g : Color ℕ) (q : Bool) : Prop where
  fixed : Respects M.fixed g
  others : ∀ i ∈ M.children, i ≠ P.y → Respects (M.supplies i (b i)) g
  cross : Respects (Word.omitPairs (Word.reservedAt P.offset) (M.root.inner P.k))
    (Tape.crossed 0 (target M.root.cmds P.k) g q)

def pinsAt (g : Color ℕ) (q : Bool) (i : ℕ) :=
  if i < 8 then M.colors P.y g q (Store.shift (P.order 0) (Site.permute i))
  else if i < 14 then g (P.offset+30+(i-8))
  else M.colors P.y g q (Store.shift (P.order ((i-14)/6+1)) (2+(i-14)%6))

def Shows := ∀ b, ∃ a t x, let E := P.chain.exterior a t x
  ∀ v, E.allows v → ∃ g q, P.Row b g q ∧
    (∀ i < P.chain.ring.r, P.pinsAt g q i = v (E.port i)) ∧
    (M.Uniform g q → ∀ i < E.width, v i = g 0)

def source (M : Memory) (j : ℕ) (g t : Color ℕ) (u : ℕ) :=
  if u < 2 then t j else g (M.input j u)

private theorem high {L : List ℕ} {v : Bool} {u : ℕ}
    (hu : u ∈ ends (Store.entries L v)) : 2 ≤ u := by
  obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
  have hm : u ∈ ends (Store.piece i v) := List.mem_flatMap.mpr ⟨e,he,hu⟩
  rw [Store.piece,Tape.rename_ends] at hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  cases v <;> simp [signal,ends] at ha <;> unfold Store.shift <;> split <;> omega

theorem supply {j : ℕ} (hj : j ∈ M.children) (v : Bool) (g t : Color ℕ)
    (h : Respects (M.supplies j v) g) :
    ∃ z, (M.word j).Colors (source M j g t) z ∧
      Tape.Phase (M.word j).cmds.length ((M.word j).endIndex v) z := by
  apply ((M.word j).realizes _ ((M.word j).end_bound v) _).mp
  rw [M.child_word hj,Store.endpoint]
  refine ⟨rfl,?_⟩
  have he : M.suppliedAt j (List.range (M.occ j).length) (!v) = M.supplies j v :=
    Memory.by_index (M.occ j) (fun x => signal x (!v))
  rw [← he,← M.all_colors (q := t j)] at h
  apply Raw.agree_on_ends h
  intro u hu
  have := high hu
  simp [source,Memory.colors,show ¬u < 2 by omega,show u ≠ 0 by omega,show u ≠ 1 by omega]

def muted (g : Color ℕ) := fun i => if i ∈ ends (Word.reservedAt P.offset) then false else g i

structure Interior (b g : Color ℕ) (q : Bool) (t : Color ℕ) (z : ℕ → Color ℕ) : Prop where
  root : M.root.Colors (P.muted g) t
  split : Tape.Split M.root.cmds.length P.k q t
  children : ∀ j ∈ M.children, j ≠ P.y →
    (M.word j).Colors (source M j g t) (z j) ∧
      Tape.Phase (M.word j).cmds.length ((M.word j).endIndex (b j)) (z j)

theorem fill {b g : Color ℕ} {q : Bool} (h : P.Row b g q) :
    ∃ t z, P.Interior b g q t z := by
  obtain ⟨t,ht,hs⟩ := P.held.reset_open P.marker.1 g q h.cross
  have ha := fun j hj hn => supply hj (b j) g t (h.others j hj hn)
  choose! z hz using ha
  exact ⟨t,z,ht,hs,hz⟩

end SmithOdd.Hub.ReadPlan
