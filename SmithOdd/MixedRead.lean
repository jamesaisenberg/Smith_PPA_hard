module
public import SmithOdd.MixedHole

/-! Resting selector when a different marker is open. The two A
occurrences are allowed to carry different values in this proof. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open Grid (Rows Values value current read_colors indices indices_mem cut cut_colors)
variable {N i j x y : ℕ} {r : Rows} {I : Inputs} {M : Hub.Memory} {A R : Keys} {g : Color ℕ}

open SelectorBlock.Interval (shift)
open Grid (direction)
variable {p : ℕ} {F : ArraySpec} {q : Schedule.Event} {v : Values}

theorem link {b : Bool} (h : Respects (signal x b) g)
    (h1 : g (x+1) = g (x+2)) (h2 : g (x+3) = g (x+4)) : g x = g (x+5) := by
  cases b <;> simp [signal] at h <;> grind

theorem spare_pairs (p : ℕ) :
    rename (shift p) SelectorBlock.start =
      [(0,p+1),(p+2,p+3),(p+4,p+5),(p+6,p+7),(p+8,p+9),(p+10,p+11),(p+12,p+13),
       (p+14,p+15),(p+16,p+17),(p+18,p+19),(p+20,p+21),(p+22,p+23),(p+24,p+25),
       (p+26,p+27),(p+28,p+29),(p+30,p+31),(p+32,p+33),(p+34,p+35),(p+36,p+37)] := rfl

theorem last_dormant (hx : x ∈ indices (more p I) y) :
    Dormant (p+38) x (rename (shift p) SelectorBlock.start) (lastCut p I v x) := by
  intro g hb hz
  rw [spare_pairs] at hb
  simp only [respects_cons] at hb
  obtain ⟨b0,b2,b4,b6,b8,b10,b12,b14,b16,b18,b20,b22,b24,b26,b28,b30,b32,b34,b36,_⟩ := hb
  simp only [lastCut,respects_append,cut_colors] at hz
  obtain ⟨⟨⟨⟨⟨hp,s1⟩,s7⟩,s15⟩,s21⟩,s29⟩ := hz
  simp only [pads,respects_cons] at hp
  have h1 : x ≠ p+1 → g (p+1) = g (p+6) :=
    fun h => link (s1 h) b2 b4
  have h7 : x ≠ p+7 → g (p+7) = g (p+12) :=
    fun h => link (s7 h) b8 b10
  have h15 : x ≠ p+15 → g (p+15) = g (p+20) :=
    fun h => link (s15 h) b16 b18
  have h21 : x ≠ p+21 → g (p+21) = g (p+26) :=
    fun h => link (s21 h) b22 b24
  have h29 : x ≠ p+29 → g (p+29) = g (p+34) :=
    fun h => link (s29 h) b30 b32
  rw [more_mem] at hx
  rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp only [Nat.add_assoc] at * <;> norm_num at * <;> grind

theorem last_gap (hx : x ∈ indices (more (Grid.left N) I) y) :
    Gap (address N) N x (lastCut (Grid.left N) I v x) := by
  rw [more_mem] at hx
  refine ⟨?_,?_,?_⟩
  · simp [address]; omega
  · simp [address]; omega
  intro k hk
  have sub {a b : ℕ} (he : k ∈ ends (cut x v a b)) : k ∈ ends (signal a (v a b)) := by
    unfold cut at he; split at he
    · contradiction
    exact he
  have hm : k ∈ ends (lastData (Grid.left N) I v) := by
    simp only [lastCut,lastData,ends_append,List.mem_append] at hk ⊢
    exact hk.imp (fun h => h.imp (fun h => h.imp (fun h => h.imp
      (fun h => h.imp_right sub) sub) sub) sub) sub
  have ht := (last_span _ _ _).mem_iff.mp hm
  rw [List.mem_range'] at ht
  simp [address]; omega

theorem middle_at (hj : j < N) (hi : main q < N) :
    middle (routes N F) q (rev q) j = middle (Block.table F) q (rev q) j := by
  by_cases h : j = main q
  · rw [h,middle,middle,Function.update_self,Function.update_self,ordinary hi]
  simp only [middle,Function.update_of_ne h,holds,overlay,rest,ordinary hj]

theorem ordinary_read (h : Grid.Touch F j x y) (hs : Grid.Safe F q y)
    (hj : j < N) (hi : main q < N) (r : Rows) (I : Inputs) (v : Values) :
    Read (width N) (domain N) (address N) (middle (routes N F) q (rev q))
      (main q) (distinguished (routes N F) q).1 (direction (main q) x) j x
      (rowsAt N r I v) (missing N r I v x j) := by
  have e : address N j = Grid.address j := ite_eq_right hj.ne
  have ei : address N (main q) = Grid.address (main q) := ite_eq_right hi.ne
  have ed : distinguished (routes N F) q = distinguished (Block.table F) q := by
    rw [distinguished,distinguished,ordinary hi]
  rw [missing,ite_eq_right hj.ne,ed]
  refine ⟨row_line ..,hj.le,?_,?_,?_⟩
  · have hg := h.gap r v
    exact ⟨e.symm ▸ hg.lower,e.symm ▸ hg.upper,by rw [e]; exact hg.bound⟩
  · rintro rfl
    rw [e,middle_at hj hi]
    exact ⟨h.same,h.special hs _ _⟩
  intro hn
  rw [e,ei,middle_at hj hi]
  exact ⟨h.other hn,h.dormant hs hn _ _⟩

theorem selector_read (hx : x ∈ indices (more (Grid.left N) I) y)
    (hq : Coherent (Grid.domain N) (Block.table F) q) (r : Rows) (v : Values) :
    Read (width N) (domain N) (address N) (middle (routes N F) q (rev q))
      (main q) (distinguished (routes N F) q).1 (direction (main q) x) N x
      (rowsAt N r I v) (missing N r I v x N) := by
  have hi : main q < N := hq.atMain
  have hn : N ∉ guards q := fun h => lt_irrefl N (hq.tests.domain N h)
  have hx' := later hx
  have hm : middle (routes N F) q (rev q) N =
      rename (shift (Grid.left N)) SelectorBlock.start := by
    simp only [middle,Function.update_of_ne hi.ne',holds,overlay,ite_eq_right hn,rest,last]
    rfl
  rw [missing,ite_eq_left rfl]
  refine ⟨row_line ..,le_rfl,last_gap hx,fun h => (hi.ne' h).elim,fun _ => ⟨?_,?_⟩⟩
  · simp only [address,hi.ne,ite_false,ite_true,Grid.address,direction,Grid.left] at hx' ⊢
    simp [show ¬x < 2+24*main q + 24 by omega,show ¬x ≤ 2+24*main q by omega,
      show ¬2+24*N+38 ≤ 2+24*main q by omega]
  rw [hm,address,ite_eq_left rfl]
  exact last_dormant hx

end SmithOdd.Undirected.MixedGrid
