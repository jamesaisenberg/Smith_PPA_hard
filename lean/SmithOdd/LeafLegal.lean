module

public import SmithOdd.LeafScope

@[expose] public section

/-! Fresh targets, including the selector step. The ordinary write in
the selector slot supplies the boundary description used by the grid.
Its main block is replaced separately. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

theorem left_big : 1 ≤ spanL M z := by unfold spanL; omega
theorem right_big : 2 ≤ spanR M z := by unfold spanR rightWidth; omega

theorem extendX (i : ℕ) (h : baseX M z i) : domain M z i := by
  have := right_big M z
  unfold domain; unfold baseX y at h; omega

theorem extendC (i : ℕ) (h : baseC M z i) : domain M z i := by
  have := left_big M z
  simp only [baseC,baseR,domain,window_mem] at h ⊢; omega

theorem freshR (i : ℕ) (h : i ∈ names (copyR M z)) :
    domain M z i ∧ ¬ baseX M z i := by
  have ht : i ∈ window (spanL M z) (spanR M z) := by
    rw [← totalR]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  rw [copyR_names] at h
  exact ⟨(window_mem.mp ht).2,not_le.mpr (window_mem.mp h).1⟩

theorem freshL (i : ℕ) (h : i ∈ names (copyL M z)) :
    domain M z i ∧ ¬ baseC M z i := by
  have ht : i ∈ window 0 (spanL M z) := by
    rw [← totalL]; exact List.mem_cons_of_mem _ h
  simp only [baseC,baseR,domain,copyL_names,window_mem] at h ht ⊢; omega

theorem filter_scope : Scoped (baseX M z) (filters M z) := by
  intro q hq
  simp only [filters,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;>
    simp only [Scope,allow,ids,baseX,A,T,x,y,spanL] <;> omega

theorem veto_scope : Scope (baseX M z) (veto M z) := by
  have h : baseL M z (port (DL M z) 3).1 := (left_bounds M z).get (Nat.zero_le _) 3
  simp only [Scope,ids,veto,baseX,x,y,baseL] at h ⊢; omega

theorem selected_scope : Scoped (baseX M z) (selected M z) :=
  (filter_scope M z).append ((LC_scope M z).mono (by
    intro i hi; unfold baseL at hi; unfold baseX y; omega))

theorem forward_legal : Legal (domain M z) (forwardWrites M z) :=
  writes_legal (copyR_order M z) ((Scoped.single (veto_scope M z)).append (selected_scope M z))
    (extendX M z) (fun i hi => (freshR M z i hi).1)
    (by rw [copyR_names]; exact List.nodup_range') (fun i hi => (freshR M z i hi).2)

theorem choose_legal {B D : ℕ → Prop} {i : ℕ} {C : List Spec} (h0 : B 0) (hi : ¬ B i)
    (hs : Scoped B C) (he : ∀ t, B t → D t) : legal D (choose C i) := by
  have hn : 0 ≠ i := fun e => hi (e ▸ h0)
  exact ⟨⟨he _ h0,he _ h0,he _ h0⟩,hs.mono he,
    fun _ => ⟨⟨hn,hn,fun h => (hn h).elim⟩,hs.avoids hi⟩⟩

theorem back_legal : Legal (domain M z) (backSteps M z) := by
  have hs := (RC_scope M z).mono (E := baseC M z) (fun _ => Or.inr)
  have hw := writes_legal (copyL_order M z) hs (extendC M z) (fun i hi => (freshL M z i hi).1)
    (by rw [copyL_names]; exact List.nodup_range') (fun i hi => (freshL M z i hi).2)
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · let B := fun i => baseR M z i ∨ i ∈ names (copyL M z)
    refine choose_legal (B := B) (.inl (.inl rfl)) ?_
      (((RC_scope M z).mono (fun _ => Or.inl)).append (scoped_zeros fun _ => Or.inr)) ?_
    · have := left_big M z
      simp only [B,baseR,copyL_names,window_mem]; omega
    · intro i hi
      exact hi.elim (fun h => extendC M z i (.inr h)) (fun h => (freshL M z i h).1)
  exact hw _ h

theorem public_legal : legal (domain M z) (publicStep M z) := by
  have h := (Scoped.single (veto_scope M z)).mono (extendX M z)
  exact ⟨h _ List.mem_cons_self,((selected_scope M z).mono (extendX M z)).append
    (scoped_zeros fun i hi => (freshR M z i hi).1),fun h => (h rfl).elim⟩

theorem source_scope : Scoped (fun i => baseL M z i ∨ i ∈ names (copyR M z)) (source M z) :=
  ((LC_scope M z).mono (fun _ => Or.inl)).append (scoped_zeros fun _ => Or.inr)

theorem needA_scope : Scope (baseL M z) (needA M z) := by
  simp only [Scope,needA,requireOne,ids,Block.neg,baseL,A,spanL]; omega

theorem first_legal : legal (domain M z) (first M z) := by
  let B := fun i => baseL M z i ∨ i ∈ names (copyR M z) ∨ i = y M z
  have hn : ¬ B (x M z) := by simp only [B,baseL,copyR_names,window_mem,x,y]; omega
  refine choose_legal (B := B) (.inl (Nat.zero_le _)) hn ?_ ?_
  · have ha := (Scoped.single (needA_scope M z)).mono (E := B) (fun _ => Or.inl)
    have hy : B (y M z) := .inr (.inr rfl)
    exact ha.append ((Scoped.single (c := Net.zero (y M z)) ⟨hy,hy,hy⟩).append
      ((source_scope M z).mono (fun _ h => h.imp_right Or.inl)))
  intro i hi
  rcases hi with hi|hi|rfl
  · exact le_trans hi (Nat.le_add_right _ _)
  · exact (freshR M z _ hi).1
  exact extendX M z _ le_rfl

theorem pivot_scope :
    Scoped (fun i => baseL M z i ∨ i ∈ names (copyR M z) ∨ i = x M z) (Script.guard (pivot M z)) := by
  let B := fun i => baseL M z i ∨ i ∈ names (copyR M z) ∨ i = x M z
  have ha := (Scoped.single (needA_scope M z)).mono (E := B) (fun _ => Or.inl)
  have hp : B (A M z) := .inl (needA_scope M z).1
  have hx : B (x M z) := .inr (.inr rfl)
  exact ha.append ((Scoped.single (c := allow M z) ⟨hp,hx,hx⟩).append
    ((source_scope M z).mono (fun _ h => h.imp_right Or.inl)))

theorem pivot_legal : legal (domain M z) (pivot M z) := by
  have hn : 0 ≠ y M z := by unfold y; omega
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _,extendX M z _ le_rfl⟩,(pivot_scope M z).mono ?_,
    fun _ => ⟨⟨hn,hn,fun _ => ⟨rfl,rfl⟩⟩,(pivot_scope M z).avoids ?_⟩⟩
  · intro i hi
    rcases hi with hi|hi|rfl
    · exact le_trans hi (Nat.le_add_right _ _)
    · exact (freshR M z _ hi).1
    exact extendX M z _ (by unfold baseX x y; omega)
  change ¬(baseL M z (y M z) ∨ y M z ∈ names (copyR M z) ∨ y M z = x M z)
  simp only [baseL,copyR_names,window_mem,x,y]; omega

theorem program_legal : Legal (fun i => i ∈ 0 :: targets (program M z)) (program M z) := by
  simp only [target_mem]
  intro t ht
  simp only [program,rest,List.mem_cons] at ht
  rcases ht with rfl|rfl|rfl|ht
  · exact first_legal M z
  · exact pivot_legal M z
  · exact public_legal M z
  exact ((forward_legal M z).append (back_legal M z).undo) _ ht

theorem writes_input {i : ℕ} {G : List Gate} (C : List Spec) (g : Gate)
    (hg : g ∈ G) (he : g.2.1.1 = i) : Mentions (writes C G) i := by
  induction G generalizing C with
  | nil => contradiction
  | cons t R ih =>
    rcases List.mem_cons.mp hg with rfl|h
    · exact ⟨send C g R,List.mem_cons_self,equation g,List.mem_cons_self,fun h => h.1 he⟩
    obtain ⟨s,hs,hu⟩ := ih (C ++ [equation t]) h
    exact ⟨s,List.mem_cons_of_mem _ hs,hu⟩

theorem back_used {i : ℕ} (hi : i ∈ window 0 (spanL M z)) : Mentions (backSteps M z) i := by
  have hw : Mentions (writes (RC M z) (copyL M z)) i := by
    rw [← totalL,List.mem_cons] at hi
    rcases hi with rfl|hi
    · apply writes_input _ (2,(1,true),(ra M z).getD 0 cold) _ rfl
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨0,?_,rfl⟩))
      simp [size]
    exact writes_used hi _
  obtain ⟨t,ht,h⟩ := hw
  exact ⟨t,List.mem_cons_of_mem _ ht,h⟩

theorem program_used (i : ℕ) (hi : i ∈ vars (program M z)) : Mentions (program M z) i := by
  have hrest : ∀ i, Mentions (forwardWrites M z ++ undo (backSteps M z)) i →
      Mentions (program M z) i := by
    rintro i ⟨t,ht,h⟩
    exact ⟨t,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)),h⟩
  rw [program_vars,List.mem_append,← totalR,List.mem_reverse] at hi
  rcases hi with hi|hi
  · rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨publicStep M z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        veto M z,List.mem_cons_self,fun h => h.2.2 rfl⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨pivot M z,List.mem_cons_of_mem _ List.mem_cons_self,
        op (pivot M z),List.mem_cons_self,fun h => h.2.2 rfl⟩
    exact hrest _ (writes_used hi _).left
  exact hrest _ (back_used M z hi).undo.right

end SmithOdd.Undirected.Book
