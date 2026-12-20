module
public import SmithOdd.LeafSocket

/-! The reference board uses an ordinary word even at the selector slot.
Only rows in which that child is passive will be compared. -/
@[expose] public section
namespace SmithOdd.Hub.Scheme
open Network Pairing

variable (D : Scheme) {y : ℕ}

def reference : Raw := D.build.raw D.isolated.toRouted.toWellPlaced

def piece (i : ℕ) := (D.word i).wires (D.loc i) (D.name i)

def bare (y : ℕ) := D.build.fixed ++ ((0 :: D.children).erase y).flatMap D.piece

def remaining (y : ℕ) := D.bare y ++ D.build.bridges

def response (y : ℕ) (v : Bool) (f : Color ℕ) :=
  Respects ((D.word y).row ((D.word y).endIndex v)) (f ∘ D.name y)

theorem base_outside {x : ℕ} (hx : x ∈ D.build.base) :
    D.reference.Outside y x := by
  rcases List.mem_cons.mp hx with h|h
  · exact .inl h
  · exact .inr (.inl h)

theorem name_outside (hy : y ∈ D.children) {i u : ℕ} (hi : i ∈ D.shape.board.rings)
    (hu : u < (D.word i).n) : D.reference.Outside y (D.name i u) := by
  by_cases hz : u = 0
  · subst u
    exact D.reference.outside_parent y i hi hy
  exact D.base_outside (D.terminals hi hu hz)

theorem piece_outside (hy : y ∈ D.children) {i x : ℕ}
    (hi : i ∈ D.shape.board.rings) (hn : i ≠ y)
    (hx : x ∈ ends (D.piece i)) : D.reference.Outside y x := by
  have hm := ((D.word i).ends_perm (D.loc i) (D.name i)).mem_iff.mp hx
  rcases List.mem_append.mp hm with hm|hm
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    exact D.name_outside hy hi (positive_mem.mp hu).2
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    by_cases hc : i = 0 ∧ k ∈ D.children
    · exact D.base_outside ((D.base_mem _).mpr (.inr (.inr
        ⟨k,hc.2,.inl (ite_eq_left hc)⟩)))
    · rw [loc,ite_eq_right hc]
      exact D.reference.outside_pos y hi hn (positive_mem.mp hk).2

theorem remaining_perm (hy : y ∈ D.children) :
    (D.reference.wires ++ D.reference.bridges).Perm (D.piece y ++ D.remaining y) := by
  have hmem : y ∈ 0 :: D.children := List.mem_cons_of_mem _ hy
  have h := (List.perm_cons_erase hmem).flatMap_right D.piece
  change ((D.build.fixed ++ (0 :: D.children).flatMap D.piece) ++ D.build.bridges).Perm _
  refine ((h.append_left _).append_right _).trans ?_
  simp only [List.flatMap_cons,remaining,bare,← List.append_assoc]
  exact ((List.perm_append_comm.append_right _).append_right _)

theorem remaining_outside (hy : y ∈ D.children) :
    ∀ x ∈ ends (D.remaining y), D.reference.Outside y x := by
  intro x hx
  rw [remaining,bare,ends_append,ends_append,List.mem_append,List.mem_append] at hx
  rcases hx with (hf|hr)|hb
  · exact D.base_outside (D.fixed_base hf)
  · obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    have hnd : (0 :: D.children).Nodup :=
      List.nodup_cons.mpr ⟨fun h => D.child_ne h rfl,D.distinct⟩
    have hn : i ≠ y := fun h => hnd.not_mem_erase (h ▸ hi)
    exact D.piece_outside hy ((List.mem_erase_of_ne hn).mp hi) hn
      (List.mem_flatMap.mpr ⟨e,he,hx⟩)
  · exact .inr (.inl hb)

theorem part_iff (hy : y ∈ D.children) (v : Bool) (f : Color ℕ) :
    D.reference.Part y (D.piece y) v f ↔
      (D.word y).Colors (f ∘ D.name y) (f ∘ D.shape.board.pos y) ∧
      Tape.Phase (D.word y).cmds.length ((D.word y).endIndex v) (f ∘ D.shape.board.pos y) := by
  have hl : D.loc y = D.shape.board.pos y := by
    funext k
    simp [loc,D.child_ne hy]
  rw [← Word.wire_iff]
  change Respects (D.piece y) f ∧ f (D.shape.board.pos y 0) = f (D.shape.board.parent y) ∧
    Ring.Uniform (D.word y).size (D.shape.board.pos y) (Mode.rowAt (D.word y).size 0 v) f ↔ _
  rw [piece,hl,Word.passive_row]
  have hz : D.name y 0 = D.shape.board.parent y := by simp [name]
  rw [hz,and_assoc,and_left_comm]
  rfl

theorem passive_word (hy : y ∈ D.children) :
    D.reference.Passive y (D.piece y) (D.response y) := by
  have hy' := D.shape.board.child hy
  constructor
  · intro v f hf
    exact ((D.word y).realizes _ ((D.word y).end_bound v) _).mpr
      ⟨_,(D.part_iff hy v f).mp hf⟩
  · intro v f hf
    obtain ⟨t,ht,hp⟩ := ((D.word y).realizes _ ((D.word y).end_bound v) _).mp hf
    obtain ⟨g,hg,hs⟩ := D.reference.fill y hy f t
    have hw : (D.word y).Colors (g ∘ D.name y) (g ∘ D.shape.board.pos y) :=
      ((D.word y).colors_congr (fun _ hi => hg _ (D.name_outside hy hy' hi)) hs).mpr ht
    refine ⟨g,(D.part_iff hy v g).mpr ⟨hw,?_⟩,hg⟩
    intro i j hij hj hr
    simp only [id_eq,Function.comp_apply]
    exact (hs _ (lt_trans hij hj)).trans ((hp i j hij hj hr).trans (hs _ hj).symm)
  · intro v f c hf he
    obtain ⟨hw,hp⟩ := (D.part_iff hy v f).mp hf
    exact (D.word y).row_anchor ((D.word y).end_bound v) hw hp
      (fun _ hi => he _ (D.name_outside hy hy' hi))


variable {U K : Pairing.Wiring}

def interfaceAt (y : ℕ) (K : Pairing.Wiring) (v : Bool) (f : Color ℕ) :=
  D.response y v f ∧ Respects K f

theorem ref_split (hy : y ∈ D.children) (hs : (D.bare y).Perm (K ++ U)) :
    D.reference.Split y (U ++ D.build.bridges) (D.piece y ++ K) := by
  have h := hs.append_right D.build.bridges
  rw [List.append_assoc] at h
  have h' : (D.remaining y).Perm (K ++ (U ++ D.build.bridges)) := h
  refine ⟨hy,?_,?_⟩
  · intro x hx
    apply D.remaining_outside hy
    obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨e,h'.mem_iff.mpr (List.mem_append_right _ he),hx⟩
  · intro f
    have hp := (D.remaining_perm hy).trans (h'.append_left (D.piece y))
    have ht : Respects (D.reference.wires ++ D.reference.bridges) f ↔
        Respects (D.piece y ++ (K ++ (U ++ D.build.bridges))) f :=
      ⟨fun h e he => h e (hp.mem_iff.mpr he),fun h e he => h e (hp.mem_iff.mp he)⟩
    rw [ht]
    simp only [respects_append]
    tauto

theorem ref_passive (hy : y ∈ D.children) (hs : (D.bare y).Perm (K ++ U)) :
    D.reference.Passive y (D.piece y ++ K) (D.interfaceAt y K) := by
  have hp := D.passive_word hy
  have he (v f) : D.reference.Part y (D.piece y ++ K) v f ↔
      D.reference.Part y (D.piece y) v f ∧ Respects K f := by
    simp only [Raw.Part,respects_append]; tauto
  constructor
  · intro v f h
    obtain ⟨h1,h2⟩ := (he v f).mp h
    exact ⟨hp.project v f h1,h2⟩
  · rintro v f ⟨h1,h2⟩
    obtain ⟨g,hg,ha⟩ := hp.extend v f h1
    refine ⟨g,(he _ _).mpr ⟨hg,Raw.agree_on_ends h2 ?_⟩,ha⟩
    intro x hx
    obtain ⟨e,he',hx⟩ := List.mem_flatMap.mp hx
    exact ha _ (D.remaining_outside hy _ (List.mem_flatMap.mpr
      ⟨e,List.mem_append_left _ (hs.mem_iff.mpr (List.mem_append_left _ he')),hx⟩))
  · exact fun v f c h => hp.anchor v f c ((he v f).mp h).1

end SmithOdd.Hub.Scheme
