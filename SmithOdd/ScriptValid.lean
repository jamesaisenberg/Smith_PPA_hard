module
public import SmithOdd.ScriptPlan
public import SmithOdd.HubLayout

/-! Logical conditions for the guarded transition compiler. -/
@[expose] public section
namespace SmithOdd.Pairing.Script
open Block Schedule

def targets (L : List Step) := L.map bit
def Scope (D : ℕ → Prop) (c : Spec) :=
  D (ids c).1 ∧ D (ids c).2.1 ∧ D (ids c).2.2
def legal (D : ℕ → Prop) (t : Step) :=
  Scope D (op t) ∧ (∀ c ∈ guard t, Scope D c) ∧
  (bit t ≠ 0 → Grid.Writable (op t) (bit t) ∧ ∀ c ∈ guard t, Grid.Avoids c (bit t))

def Mentions (L : List Step) (x : ℕ) :=
  ∃ t ∈ L, ∃ c ∈ op t :: guard t, ¬ Grid.Avoids c x

structure Valid (L : List Step) : Prop where
  nonempty : L ≠ []
  unique : (Grid.hiddenIds (targets L)).Nodup
  all : ∀ t ∈ L, legal (fun x => x ∈ 0 :: targets L) t
  used : ∀ x ∈ Grid.hiddenIds (targets L), Mentions L x
  start : ∀ v : Setting, v 0 = false → ¬ Start v L
  joins : ∀ v : Setting, v 0 = false → Joins v L

variable {L P R : List Step} {t : Step} {c : Spec} {v : Setting} {x : ℕ} {D : ℕ → Prop}

theorem bit_at (h : L = P ++ t :: R) :
    (targets L).getD P.length 0 = bit t := by
  simp [targets,h,List.getD_eq_getElem?_getD]

theorem chunk_scope (ht : legal D t) (hc : c ∈ chunk t) : Scope D c := by
  obtain ⟨hop,hg,_⟩ := ht
  simp only [chunk,boundary,List.mem_append,List.mem_singleton] at hc
  rcases hc with ((hc|hc)|hc)|hc
  · exact hg c hc
  · unfold condition at hc
    split_ifs at hc <;> simp only [List.mem_singleton,List.not_mem_nil] at hc
    · exact hc.symm ▸ hop
    · subst c; exact ⟨hop.2.2,hop.2.2,hop.2.2⟩
  · exact hg c hc
  · exact hc.symm ▸ hop

theorem Valid.listed (h : Valid L) :
    Grid.Listed (size L) (rows (blocks L)) (targets L) := by
  intro i hi
  change Scope (fun x => x ∈ 0 :: targets L) (blocks L i)
  have hm : blocks L i ∈ layout L := by
    change i < (layout L).length at hi
    simp only [blocks,atSlot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some,List.getElem_mem]
  rcases List.mem_append.mp hm with hh|hh
  · obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hh
    exact chunk_scope (h.all _ ht) hc
  · rw [List.mem_singleton.mp hh]
    exact ⟨List.mem_cons_self,List.mem_cons_self,List.mem_cons_self⟩

theorem Mentions.in_layout (h : Mentions L x) :
    ∃ i < size L, ¬ Grid.Avoids (blocks L i) x := by
  obtain ⟨t,ht,c,hc,hn⟩ := h
  have hm : c ∈ layout L := List.mem_append_left _
    (List.mem_flatMap.mpr ⟨t,ht,by
      simp only [chunk,List.mem_append,List.mem_singleton]
      rcases List.mem_cons.mp hc with hc|hc <;> tauto⟩)
  obtain ⟨P,R,he⟩ := List.mem_iff_append.mp hm
  exact ⟨P.length,by simp [size,he],by rw [blocks,lookup_eq _ _ _ he]; exact hn⟩

theorem Valid.checked (h : Valid L) : Grid.Verified (plan h.nonempty) (targets L) where
  length := by simp [targets,events_length]
  distinct := h.unique
  listed := h.listed
  used _ hm := (h.used _ hm).in_layout
  safe U q V he hn := by
    obtain ⟨P,t,R,hL,hP,rfl⟩ := reflect he
    rw [hP,bit_at hL] at hn ⊢
    obtain ⟨hw,hg⟩ := (h.all t (by simp [hL])).2.2 hn
    exact ⟨fun _ hi => hg _ (guard_slot hL hi),by rw [main_slot hL]; exact hw⟩
  correct v hv := all_correct (h.joins v hv)
  beginFalse v hv hpass := h.start v hv ((initial_iff h.nonempty).mp hpass)
  endFalse _ _ := final_false h.nonempty

end SmithOdd.Pairing.Script
