module
public import SmithOdd.HubSlots

/-! Projection of the physical wiring to independent rows. A stored
bit is complemented because the first passive phase denotes 1. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

open Network

variable {N i j x y : ℕ} {r : Rows} {C A R : Keys} {M : Hub.Memory}
    {b : Setting} {g : Color ℕ}

def value (b : Setting) (y : ℕ) := if y = 0 then false else !b y

def current (b : Setting) (y : ℕ) (A : Keys) (x z : ℕ) :=
  if z = y then decide (x ∈ A) else value b z

abbrev Values := ℕ → ℕ → Bool

def rowData (r : Rows) (v : Values) (i : ℕ) :=
  ports (left i) (v (left i+1) (r i).1) (v (left i+7) (r i).2.1) (v (left i+15) (r i).2.2)

def cut (x : ℕ) (v : Values) (a y : ℕ) := if x = a then [] else signal a (v a y)

def missing (r : Rows) (v : Values) (x i : ℕ) :=
  cut x v (left i+1) (r i).1 ++ cut x v (left i+7) (r i).2.1 ++
    cut x v (left i+15) (r i).2.2 ++ pad (left i)

structure Assigned (N : ℕ) (r : Rows) (M : Hub.Memory) : Prop where
  fixed : M.fixed = Grid.fixed N r
  occ : M.occ = Grid.occ N r
  listed : Listed N r M.children

theorem read_colors {L : Keys} {b : Bool} :
    Respects (Hub.Memory.readList L b) g ↔ ∀ x ∈ L, Respects (signal x b) g :=
  Hub.Memory.flat_colors

theorem fixed_colors :
    Respects (fixed N r) g ↔
      (g 1 = g 2 ∧ g (width N-1) = g 0) ∧
      (∀ i < N, Respects (pad (left i)) g) ∧
      ∀ x ∈ occ N r 0, Respects (signal x false) g := by
  rw [fixed,respects_append,respects_append,padding,Hub.Memory.flat_colors,read_colors]
  simp [spacers,Respects,and_assoc]

theorem all_colors {v : Values} :
    (∀ i < N, Respects (rowData r v i) g) ↔
    (∀ i < N, Respects (pad (left i)) g) ∧
    ∀ z x, x ∈ occ N r z → Respects (signal x (v x z)) g := by
  simp only [rowData,ports,respects_append,occ_mem]
  constructor
  · intro h
    refine ⟨fun i hi => (h i hi).2,?_⟩
    rintro z x ⟨i,hi,hx⟩
    have hh := h i hi
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  · rintro ⟨h1,h2⟩ i hi
    exact ⟨⟨⟨h2 _ _ ⟨i,hi,.inl ⟨rfl,rfl⟩⟩,h2 _ _ ⟨i,hi,.inr (.inl ⟨rfl,rfl⟩)⟩⟩,
      h2 _ _ ⟨i,hi,.inr (.inr ⟨rfl,rfl⟩)⟩⟩,h1 _ hi⟩

theorem Assigned.supplies (h : Assigned N r M) (b : Setting) :
    Supplies (width N) (domain N) (data r (value b)) (M.external b) := by
  intro f
  change _ ↔ _ ∧ _ ∧ ∀ i < N, Respects (rowData r (fun _ => value b) i) f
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
    have hm := (List.mem_cons.mp (h.listed.member (indices_mem.mp hx))).resolve_left hz
    simpa [value,hz] using hs z hm x hx
  · rintro ⟨h1,h2,hp,hs⟩
    exact ⟨⟨⟨h1,h2⟩,hp,fun x hx => hs 0 x hx⟩,fun z hz x hx => by
      simpa [value,hn z hz] using hs z x hx⟩

theorem unique {z y : ℕ} (hy : x ∈ occ N r y) (hz : x ∈ occ N r z) : y = z := by
  obtain ⟨i,_,hi⟩ := occ_mem.mp hy
  obtain ⟨j,_,hj⟩ := occ_mem.mp hz
  unfold left at hi hj
  have he : i = j := by omega
  subst j
  omega

theorem distinct (N : ℕ) (r : Rows) (y : ℕ) : (occ N r y).Nodup := by
  induction N with
  | zero => exact .nil
  | succ N ih =>
    have he : occ (N+1) r y = occ N r y ++ indices (entries r N) y := by
      simp [occ,indices,slots,List.range_succ]
    rw [he,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · simp only [entries,indices,List.filter_cons,List.filter_nil,beq_iff_eq]
      split_ifs <;> simp
    · intro x hx z hz
      obtain ⟨i,hi,hm⟩ := occ_mem.mp hx
      simp only [indices_mem,entries,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,left] at hz
      unfold left at hm
      rcases hm with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
        rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|h <;> first | contradiction | omega

theorem cut_colors {v : Values} {a z : ℕ} :
    Respects (cut x v a z) g ↔ (x ≠ a → Respects (signal a (v a z)) g) := by
  unfold cut
  by_cases h : x = a
  · simp [h,Respects]
  simp [h]

theorem missing_colors {v : Values} :
    (∀ i < N, Respects (missing r v x i) g) ↔
    (∀ i < N, Respects (pad (left i)) g) ∧
    ∀ z w, w ∈ occ N r z → x ≠ w → Respects (signal w (v w z)) g := by
  simp only [missing,respects_append,cut_colors,occ_mem]
  constructor
  · intro h
    refine ⟨fun i hi => (h i hi).2,?_⟩
    rintro z w ⟨i,hi,hw⟩
    have hh := h i hi
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  · rintro ⟨h1,h2⟩ i hi
    exact ⟨⟨⟨h2 _ _ ⟨i,hi,.inl ⟨rfl,rfl⟩⟩,h2 _ _ ⟨i,hi,.inr (.inl ⟨rfl,rfl⟩)⟩⟩,
      h2 _ _ ⟨i,hi,.inr (.inr ⟨rfl,rfl⟩)⟩⟩,h1 _ hi⟩

theorem Assigned.hole (h : Assigned N r M) (hy : y ∈ M.children)
    (he : M.occ y = A ++ x :: R) (b : Setting) (g : Color ℕ) :
    HoleData M y b A R g ↔
      g 1 = g 2 ∧ g (width N-1) = g 0 ∧
      ∀ i < N, Respects (missing r (current b y A) x i) g := by
  have hy0 : y ≠ 0 := M.scheme.child_ne hy
  rw [h.occ] at he
  have hnd := distinct N r y
  have hx : x ∈ Grid.occ N r y := by rw [he]; simp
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
    have hm := (List.mem_cons.mp (h.listed.member (indices_mem.mp hw))).resolve_left hz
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
      have hm : w ∈ Grid.occ N r y := by rw [he]; simp [hw]
      simpa [current,hw] using hs _ _ hm hne
    · intro w hw
      have hw' : w ∉ A := fun hm => hd w hm w (List.mem_cons_of_mem _ hw) rfl
      have hne : x ≠ w := fun hh => hxR (hh.symm ▸ hw)
      have hm : w ∈ Grid.occ N r y := by rw [he]; simp [hw]
      simpa [current,hw'] using hs _ _ hm hne

theorem missing_away {v : Values} (hx : Inside (left j) (left j+24) x) (hi : i ≠ j) :
    missing r v x i = rowData r v i := by
  unfold Inside left at hx
  simp [missing,rowData,ports,cut,left,show x ≠ 2+24*i+1 by omega,show x ≠ 2+24*i+7 by omega,
    show x ≠ 2+24*i+15 by omega]

theorem Assigned.wire (h : Assigned N r M) (hy : y ∈ M.children)
    (he : M.occ y = A ++ x :: R) (hj : j < N) (hx : Inside (left j) (left j+24) x)
    (b : Setting) (g : Color ℕ) :
    HoleData M y b A R g ↔ WireData (width N) (domain N) (rowData r (current b y A))
      j (missing r (current b y A) x j) g := by
  rw [h.hole hy he,WireData]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hv
    exact ⟨hv j hj,fun i hi hn => by rw [← missing_away hx hn]; exact hv _ hi⟩
  · rintro ⟨hj',hi'⟩ i hi
    by_cases h : i = j
    · exact h ▸ hj'
    rw [missing_away hx h]
    exact hi' _ hi h

theorem row_line (N : ℕ) (r : Rows) (v : Values) :
    Line (width N) (domain N) address (rowData r v) :=
  line_of_ends N (fun _ _ => ports_ends _ _ _ _)

end SmithOdd.Pairing.Schedule.Grid
