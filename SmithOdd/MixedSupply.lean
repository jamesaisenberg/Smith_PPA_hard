module
public import SmithOdd.MixedSlots

/-! Supply the mixed line from the passive memory. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open Grid (Rows Values value current read_colors indices indices_mem cut cut_colors)
variable {N i j x y : ℕ} {r : Rows} {I : Inputs} {M : Hub.Memory} {A R : Keys} {g : Color ℕ}

structure Assigned (N : ℕ) (r : Rows) (I : Inputs) (M : Hub.Memory) : Prop where
  fixed : M.fixed = MixedGrid.fixed N r I
  occ : M.occ = MixedGrid.occ N r I
  listed : Grid.Listed N r M.children
  extra : Listed I M.children

theorem Assigned.member (h : Assigned N r I M) (hx : x ∈ MixedGrid.occ N r I y) :
    y ∈ 0 :: M.children := by
  rw [occ_eq,List.mem_append] at hx
  rcases hx with hx|hx
  · exact h.listed.member (indices_mem.mp hx)
  have hh := indices_mem.mp hx
  obtain ⟨ha,ht,hu,hv⟩ := h.extra
  simp [more] at hh
  exact List.mem_cons_of_mem _ (by rcases hh with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption)

def lastData (p : ℕ) (I : Inputs) (v : Values) :=
  pads p ++ signal (p+1) (v (p+1) I.t) ++ signal (p+7) (v (p+7) I.x) ++
  signal (p+15) (v (p+15) I.a) ++ signal (p+21) (v (p+21) I.y) ++ signal (p+29) (v (p+29) I.a)

def rowsAt (N : ℕ) (r : Rows) (I : Inputs) (v : Values) (i : ℕ) :=
  if i = N then lastData (Grid.left N) I v else Grid.rowData r v i

theorem lastData_eq (N : ℕ) (I : Inputs) (b : Setting) :
    lastData (Grid.left N) I (fun _ => b) = extra N I b := by
  generalize hp : Grid.left N = p
  unfold extra
  rw [hp]
  simp only [lastData]
  cases b I.a <;> cases b I.t <;> cases b I.x <;> cases b I.y <;> rfl

theorem rowsAt_eq (N : ℕ) (F : ArraySpec) (I : Inputs) (b : Setting) :
    rowsAt N (rows F) I (fun _ => b) = bank N F I b := by
  funext i
  rw [rowsAt,bank,lastData_eq]; rfl

theorem fixed_colors :
    Respects (fixed N r I) g ↔
      (g 1 = g 2 ∧ g (width N-1) = g 0) ∧
      ((∀ i < N, Respects (Grid.pad (Grid.left i)) g) ∧ Respects (pads (Grid.left N)) g) ∧
      ∀ x ∈ occ N r I 0, Respects (signal x false) g := by
  rw [fixed,respects_append,respects_append,padding,respects_append,Grid.padding,
    Hub.Memory.flat_colors,read_colors]
  simp [spacers,Respects,and_assoc]

theorem last_colors {p : ℕ} {v : Values} :
    Respects (lastData p I v) g ↔ Respects (pads p) g ∧
      ∀ z x, x ∈ indices (more p I) z → Respects (signal x (v x z)) g := by
  simp only [lastData,respects_append,indices_mem,more,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
    refine ⟨hp,?_⟩
    rintro z x (he|he|he|he|he) <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he <;> assumption
  rintro ⟨hp,h⟩
  exact ⟨⟨⟨⟨⟨hp,h _ _ (.inl rfl)⟩,h _ _ (.inr (.inl rfl))⟩,
    h _ _ (.inr (.inr (.inl rfl)))⟩,h _ _ (.inr (.inr (.inr (.inl rfl))))⟩,
    h _ _ (.inr (.inr (.inr (.inr rfl))))⟩

theorem split_last {P : ℕ → Prop} {Q : Prop} :
    (∀ i, domain N i → if i = N then Q else P i) ↔ (∀ i < N, P i) ∧ Q := by
  constructor
  · exact fun h => ⟨fun i hi => by simpa [hi.ne] using h i hi.le,by simpa using h N le_rfl⟩
  rintro ⟨h,hq⟩ i hi
  split
  · exact hq
  · exact h i (lt_of_le_of_ne hi ‹_›)

theorem all_colors {v : Values} :
    (∀ i, domain N i → Respects (rowsAt N r I v i) g) ↔
    ((∀ i < N, Respects (Grid.pad (Grid.left i)) g) ∧ Respects (pads (Grid.left N)) g) ∧
    ∀ z x, x ∈ occ N r I z → Respects (signal x (v x z)) g := by
  simp only [rowsAt,apply_ite (fun w => Respects w g),split_last,Grid.all_colors,last_colors,
    occ_eq,List.mem_append,or_imp,forall_and]
  tauto

theorem Assigned.supplies (h : Assigned N r I M) (b : Setting) :
    Supplies (width N) (domain N) (rowsAt N r I (fun _ => value b)) (M.external b) := by
  intro f
  change _ ↔ _ ∧ _ ∧ ∀ i, domain N i → Respects (rowsAt N r I (fun _ => value b) i) f
  rw [Hub.Memory.external_iff,all_colors,h.fixed,fixed_colors]
  simp only [Hub.Memory.supplies,h.occ,show ∀ L v,
    (L.flatMap fun x => signal x v) = Hub.Memory.readList L v from fun _ _ => rfl,read_colors]
  have hn (z : ℕ) (hz : z ∈ M.children) : z ≠ 0 := M.scheme.child_ne hz
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,hp,hf⟩,hs⟩
    refine ⟨h1,h2,hp,?_⟩
    intro z x hx
    by_cases hz : z = 0
    · exact hz ▸ hf _ (hz ▸ hx)
    have hm := (List.mem_cons.mp (h.member hx)).resolve_left hz
    simpa [value,hz] using hs z hm x hx
  · rintro ⟨h1,h2,hp,hs⟩
    exact ⟨⟨⟨h1,h2⟩,hp,fun x hx => hs 0 x hx⟩,fun z hz x hx => by
      simpa [value,hn z hz] using hs z x hx⟩


end SmithOdd.Undirected.MixedGrid
