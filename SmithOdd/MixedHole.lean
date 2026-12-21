module
public import SmithOdd.MixedSupply

/-! The data visible at one open six-contact read. -/
@[expose] public section
namespace SmithOdd.Undirected.MixedGrid
open Network Pairing Pairing.Schedule Pairing.Block Tape
open SelectorBlock.Interval (relocate far)

open Grid (Rows Values value current read_colors indices indices_mem cut cut_colors)
variable {N i j x y : ℕ} {r : Rows} {I : Inputs} {M : Hub.Memory} {A R : Keys} {g : Color ℕ}

theorem more_mem {p : ℕ} : x ∈ indices (more p I) y ↔
    (x = p+1 ∧ y = I.t) ∨ (x = p+7 ∧ y = I.x) ∨ (x = p+15 ∧ y = I.a) ∨
    (x = p+21 ∧ y = I.y) ∨ (x = p+29 ∧ y = I.a) := by
  simp [indices_mem,more]

theorem earlier {z : ℕ} (h : x ∈ Grid.occ N r z) : x < Grid.left N := by
  obtain ⟨i,hi,hh⟩ := Grid.occ_mem.mp h
  unfold Grid.left at hh ⊢; omega

theorem later {p : ℕ} (h : x ∈ indices (more p I) y) : p < x := by
  rw [more_mem] at h; omega

theorem unique {z : ℕ} (hy : x ∈ occ N r I y) (hz : x ∈ occ N r I z) : y = z := by
  rw [occ_eq,List.mem_append] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact Grid.unique hy hz
  · exact (lt_asymm (earlier hy) (later hz)).elim
  · exact (lt_asymm (earlier hz) (later hy)).elim
  rw [more_mem] at hy hz; omega

theorem distinct (N : ℕ) (r : Rows) (I : Inputs) (y : ℕ) : (occ N r I y).Nodup := by
  rw [occ_eq,List.nodup_append]
  refine ⟨Grid.distinct ..,?_,?_⟩
  · have h : ((more (Grid.left N) I).map Prod.fst).Nodup := by simp [more]
    unfold indices
    exact h.sublist ((List.filter_sublist ..).map _)
  intro x hx w hw h; subst w
  exact lt_asymm (earlier hx) (later hw)

def lastCut (p : ℕ) (I : Inputs) (v : Values) (x : ℕ) :=
  pads p ++ cut x v (p+1) I.t ++ cut x v (p+7) I.x ++ cut x v (p+15) I.a ++
    cut x v (p+21) I.y ++ cut x v (p+29) I.a

def missing (N : ℕ) (r : Rows) (I : Inputs) (v : Values) (x i : ℕ) :=
  if i = N then lastCut (Grid.left N) I v x else Grid.missing r v x i

theorem last_cut_colors {p : ℕ} {v : Values} :
    Respects (lastCut p I v x) g ↔ Respects (pads p) g ∧
      ∀ z w, w ∈ indices (more p I) z → x ≠ w → Respects (signal w (v w z)) g := by
  simp only [lastCut,respects_append,cut_colors,more_mem]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
    refine ⟨hp,?_⟩
    rintro z w (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> assumption
  rintro ⟨hp,h⟩
  exact ⟨⟨⟨⟨⟨hp,h _ _ (.inl ⟨rfl,rfl⟩)⟩,h _ _ (.inr (.inl ⟨rfl,rfl⟩))⟩,
    h _ _ (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩,h _ _ (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))⟩,
    h _ _ (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))⟩

theorem missing_colors {v : Values} :
    (∀ i, domain N i → Respects (missing N r I v x i) g) ↔
    ((∀ i < N, Respects (Grid.pad (Grid.left i)) g) ∧ Respects (pads (Grid.left N)) g) ∧
    ∀ z w, w ∈ occ N r I z → x ≠ w → Respects (signal w (v w z)) g := by
  simp only [missing,apply_ite (fun w => Respects w g),split_last,Grid.missing_colors,last_cut_colors,
    occ_eq,List.mem_append,or_imp,forall_and]
  tauto

theorem Assigned.hole (h : Assigned N r I M) (hy : y ∈ M.children)
    (he : M.occ y = A ++ x :: R) (b : Setting) (g : Color ℕ) :
    HoleData M y b A R g ↔
      g 1 = g 2 ∧ g (width N-1) = g 0 ∧
      ∀ i, domain N i → Respects (missing N r I (current b y A) x i) g := by
  have hy0 : y ≠ 0 := M.scheme.child_ne hy
  rw [h.occ] at he
  have hnd := distinct N r I y
  have hx : x ∈ MixedGrid.occ N r I y := by rw [he]; simp
  rw [he,List.nodup_append] at hnd
  have hd := hnd.2.2
  have hxR := (List.nodup_cons.mp hnd.2.1).1
  rw [HoleData,h.fixed,fixed_colors,read_colors,read_colors,missing_colors]
  simp only [Hub.Memory.supplies,h.occ,show ∀ L v,
    (L.flatMap fun x => signal x v) = Hub.Memory.readList L v from fun _ _ => rfl,read_colors]
  have hn (z : ℕ) (hz : z ∈ M.children) : z ≠ 0 := M.scheme.child_ne hz
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,hp,hf⟩,hs,hA,hR⟩
    refine ⟨h1,h2,hp,?_⟩
    intro z w hw hne
    by_cases hzy : z = y
    · subst z
      rw [he,List.mem_append,List.mem_cons] at hw
      rcases hw with hw|hw|hw
      · simpa [current,hw] using hA _ hw
      · exact (hne hw.symm).elim
      have hw' : w ∉ A := fun hm => hd w hm w (List.mem_cons_of_mem _ hw) rfl
      simpa [current,hw'] using hR _ hw
    by_cases hz : z = 0
    · subst z
      simpa [current,Ne.symm hy0,value] using hf _ hw
    have hm := (List.mem_cons.mp (h.member hw)).resolve_left hz
    simpa [current,hzy,value,hz] using hs z hm hzy w hw
  · rintro ⟨h1,h2,hp,hs⟩
    refine ⟨⟨⟨h1,h2⟩,hp,?_⟩,?_,?_,?_⟩
    · intro w hw
      have hne : x ≠ w := fun hh => hy0 (unique hx (hh.symm ▸ hw))
      simpa [current,Ne.symm hy0,value] using hs _ _ hw hne
    · intro z hz hzy w hw
      have hne : x ≠ w := fun hh => hzy (unique (hh.symm ▸ hw) hx)
      simpa [current,hzy,value,hn z hz] using hs _ _ hw hne
    · intro w hw
      have hne := Ne.symm (hd _ hw x List.mem_cons_self)
      have hm : w ∈ MixedGrid.occ N r I y := by rw [he]; simp [hw]
      simpa [current,hw] using hs _ _ hm hne
    · intro w hw
      have hw' : w ∉ A := fun hm => hd w hm w (List.mem_cons_of_mem _ hw) rfl
      have hne : x ≠ w := fun hh => hxR (hh.symm ▸ hw)
      have hm : w ∈ MixedGrid.occ N r I y := by rw [he]; simp [hw]
      simpa [current,hw'] using hs _ _ hm hne


theorem last_span (p : ℕ) (I : Inputs) (v : Values) :
    (ends (lastData p I v)).Perm (List.range' (p+1) 38) := by
  simp only [lastData,ends_append,List.append_assoc]
  exact (List.Perm.append_left _ ((Grid.signal_ends ..).append
    ((Grid.signal_ends ..).append ((Grid.signal_ends ..).append
    ((Grid.signal_ends ..).append (Grid.signal_ends ..)))))).trans (more_span p I)

theorem row_line (N : ℕ) (r : Rows) (I : Inputs) (v : Values) :
    Line (width N) (domain N) (address N) (rowsAt N r I v) := by
  have l := line N (fun _ => Script.stop) I (fun _ => false)
  refine ⟨l.width,l.span,l.cover,l.left,l.last,l.apart,?_⟩
  intro i hi
  by_cases he : i = N
  · subst i
    rw [rowsAt,address,ite_eq_left rfl,ite_eq_left rfl]
    have hp := l.data N le_rfl
    rw [address,bank,ite_eq_left rfl,ite_eq_left rfl,← lastData_eq] at hp
    exact ((last_span _ _ v).trans (last_span _ _ _).symm).trans hp
  rw [rowsAt,address,ite_eq_right he,ite_eq_right he]
  exact (Grid.row_line N r v).data i (lt_of_le_of_ne hi he)

theorem missing_away {v : Values} (hi : domain N i)
    (hx : ¬ Inside (address N i).1 (address N i).2 x) :
    missing N r I v x i = rowsAt N r I v i := by
  by_cases he : i = N
  · subst i
    rw [address,ite_eq_left rfl] at hx
    change ¬(Grid.left N < x ∧ x < Grid.left N + 38) at hx
    simp [missing,rowsAt,lastCut,lastData,cut,show x ≠ Grid.left N+1 by omega,
      show x ≠ Grid.left N+7 by omega,show x ≠ Grid.left N+15 by omega,
      show x ≠ Grid.left N+21 by omega,show x ≠ Grid.left N+29 by omega]
  rw [address,ite_eq_right he] at hx
  change ¬(Grid.left i < x ∧ x < Grid.left i + 24) at hx
  simp [missing,rowsAt,he,Grid.missing,Grid.rowData,Grid.ports,cut,show x ≠ Grid.left i+1 by omega,
    show x ≠ Grid.left i+7 by omega,show x ≠ Grid.left i+15 by omega]

theorem Assigned.wire (h : Assigned N r I M) (hy : y ∈ M.children)
    (he : M.occ y = A ++ x :: R) (hj : domain N j)
    (hx : Inside (address N j).1 (address N j).2 x) (b : Setting) (g : Color ℕ) :
    HoleData M y b A R g ↔ WireData (width N) (domain N) (rowsAt N r I (current b y A))
      j (missing N r I (current b y A) x j) g := by
  rw [h.hole hy he,WireData]
  have ha (i : ℕ) (hi : domain N i) (hn : i ≠ j) :
      ¬ Inside (address N i).1 (address N i).2 x := by
    have := apart hi hj hn
    unfold Inside at hx ⊢; omega
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hv
    exact ⟨hv j hj,fun i hi hn => by rw [← missing_away hi (ha i hi hn)]; exact hv _ hi⟩
  rintro ⟨hj',hi'⟩ i hi
  by_cases h : i = j
  · exact h ▸ hj'
  rw [missing_away hi (ha i hi h)]
  exact hi' _ hi h

end SmithOdd.Undirected.MixedGrid
