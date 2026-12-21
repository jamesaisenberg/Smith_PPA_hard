import ShortSteps

/-! Isolation on the concrete selectors of the center schedule. In particular
we check the four arguments, including those masked by constants. -/
namespace SmithOdd.Short.Steps
open Undirected Short.Tape Pairing Pairing.Schedule Pairing.Block Pairing.Net
open Pairing.Record (window_add)
open Pairing.Script (hot cold)

def used (b : Sel) (i : ℕ) := i = b.1.1 ∨ i = b.2.1.1 ∨ i = b.2.2.1.1 ∨ i = b.2.2.2.1
def scope (B : ℕ → Prop) (H : Guard) := ∀ e ∈ H, ∀ i, used e.1 i → B i
def isolated (c : Center) :=
  c.main.2.2.2 = (c.target,false) ∧ c.main.1.1 ≠ c.target ∧
    c.main.2.1.1 ≠ c.target ∧ c.main.2.2.1.1 ≠ c.target ∧
    ∀ e ∈ c.guard, ¬used e.1 c.target
def safe (L : List Center) := ∀ c ∈ L, c.target ≠ 0 → isolated c
def targets (L : List Center) := L.map Center.target

theorem used_iff (b : Sel) (i : ℕ) :
    used b i ↔ i ∈ (inputs b).map Prod.fst := by
  simp only [used,inputs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
  tauto

variable {H J : Guard} {B E : ℕ → Prop} {Q : List Gate}

theorem scope.append (h : scope B H) (h' : scope B J) : scope B (H ++ J) :=
  fun e he => (List.mem_append.mp he).elim (h e) (h' e)

theorem scope.mono (h : scope B H) (f : ∀ i, B i → E i) : scope E H :=
  fun e he i hi => f _ (h e he i hi)

theorem scope.avoids (h : scope B H) {j : ℕ} (hj : ¬ B j) :
    ∀ e ∈ H, ¬used e.1 j := fun e he hh => hj (h e he j hh)

theorem scope.one {b : Sel} {d : Bool} (h : ∀ i, used b i → B i) : scope B [(b,d)] := by
  intro e he; rw [List.mem_singleton.mp he]; exact h

theorem scoped_zero (h0 : B 0) (h : ∀ i ∈ names Q, B i) : scope B (zeros Q) := by
  intro e he i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  rcases hi with rfl|rfl|rfl|rfl
  · exact h0
  · exact h0
  · exact h0
  exact h _ hj

theorem scoped_eqs (h0 : E 0) (ho : Ordered B Q)
    (hB : ∀ i, B i → E i) (hQ : ∀ i ∈ names Q, E i) : scope E (mains Q) := by
  intro e he i hi
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
  obtain ⟨ha,hb,hw⟩ := ho.scoped hB hQ (equation g) (List.mem_map_of_mem hg)
  rcases hi with rfl|rfl|rfl|rfl
  · exact h0
  · exact ha
  · exact hb
  exact hw

theorem writes_safe (h0 : B 0) (ho : Ordered B Q) (hs : scope B H)
    (hu : (names Q).Nodup) (hf : ∀ i ∈ names Q, ¬B i) : safe (writes H Q) := by
  induction Q generalizing B H with
  | nil => simp [safe,writes]
  | cons g Q ih =>
    change (g.1 :: names Q).Nodup at hu
    obtain ⟨hn,hq⟩ := List.nodup_cons.mp hu
    have hg : ¬ B g.1 := hf _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := ho.head
    rw [writes]
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · intro h
      refine ⟨rfl,Ne.symm h,fun he => hg ((show g.2.1.1 = g.1 from he) ▸ ha),fun he => hg ((show g.2.2.1 = g.1 from he) ▸ hb),?_⟩
      have hh : scope (fun i => B i ∨ i ∈ names Q) (H ++ zeros Q) :=
        (hs.mono (fun _ => Or.inl)).append (scoped_zero (.inl h0) (fun _ => Or.inr))
      exact hh.avoids (not_or.mpr ⟨hg,hn⟩)
    · refine ih (.inl h0) ho.tail ?_ hq ?_ c hc
      · refine (hs.mono (fun _ => Or.inl)).append (.one ?_)
        intro i hi
        rcases hi with rfl|rfl|rfl|rfl
        · exact Or.inl h0
        · exact Or.inl ha
        · exact Or.inl hb
        exact Or.inr rfl
      · exact fun i hi => not_or.mpr ⟨hf _ (List.mem_cons_of_mem _ hi),fun he => hn (he ▸ hi)⟩

theorem safe.undo {L : List Center} (h : safe L) : safe (Steps.undo L) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact h d (List.mem_reverse.mp hd)

theorem writes_targets (H : Guard) (Q : List Gate) : targets (writes H Q) = names Q := by
  induction Q generalizing H with
  | nil => rfl
  | cons g Q ih => exact congrArg (List.cons g.1) (ih _)

variable (M : Networks) (z : Known)

theorem leftMain : scope (baseL M z) (mains (LG M z)) := by
  refine scoped_eqs (Nat.zero_le _) (lg_order M z) ?_ ?_
  · intro i hi; simp only [baseL,T,stop,List.mem_cons,window_mem] at *; omega
  · intro i hi; simp only [baseL,T,stop,lg_names,window_mem] at *; omega

theorem rightMain : scope (baseR M z) (mains (RG M z)) := by
  refine scoped_eqs (.inl rfl) ((M.right.realizes z).ordered (T M z)) ?_ ?_
  · intro i hi; simp only [baseR,spanR,List.mem_cons,window_mem] at *; omega
  · intro i hi; rw [rg_names] at hi
    simp only [baseR,spanR,window_mem] at *; omega

theorem checkScope : scope (baseL M z) [(check M z,true)] := by
  have hp : baseL M z (LV M z).1 := (left_bounds M z).get (Nat.zero_le _) 0
  apply scope.one
  intro i hi
  simp only [used,check,hot,cold,baseL] at hi hp ⊢
  omega

theorem srcScope : scope (fun i => baseL M z i ∨ i ∈ names (F M z)) (source M z) :=
  (((checkScope M z).append (leftMain M z)).mono (fun _ => Or.inl)).append
    (scoped_zero (.inl (Nat.zero_le _)) (fun _ => Or.inr))

theorem first_safe : isolated (cx M z) ∧ isolated (cy M z) := by
  have hn (i : ℕ) (h : T M z < i ∧ i ≤ y M z) :
      ∀ e ∈ source M z, ¬used e.1 i := by
    refine (srcScope M z).avoids ?_
    simp only [baseL,F_names,window_mem]
    omega
  have hx := hn (x M z) (by unfold x y; omega)
  have hy := hn (y M z) (by unfold y; omega)
  simp only [isolated,cx,cy,beginX,chooseY,cold,A,T,x,y]
  exact ⟨⟨trivial,by omega,by omega,by omega,hx⟩,⟨trivial,by omega,by omega,by omega,hy⟩⟩

theorem awayScope : scope (baseX M z) (away M z) := by
  have hp : baseL M z (D M z).1 := (left_bounds M z).get (Nat.zero_le _) 3
  refine scope.append ?_ ((leftMain M z).mono (by unfold baseL baseX y; omega))
  refine scope.append (H := [(veto M z,true)]) (.one ?_) ?_
  · intro i hi; simp only [used,veto,cold,hot,x,y,baseL,baseX] at *; omega
  refine scope.append (H := [(chooseY M z,true)]) (.one ?_) ((checkScope M z).mono
    (by unfold baseL baseX y; omega))
  intro i hi; simp only [used,chooseY,A,T,x,y,baseL,baseX] at *; omega

theorem backScope : scope (baseC M z) (back M z) := by
  refine scope.append (H := [(finishC M z,true)]) (.one ?_) ((rightMain M z).mono (fun _ => Or.inr))
  have hp : baseR M z (RV M z).1 := (right_bounds M z).get (.inl rfl) 0
  intro i hi; simp only [used,finishC,cold,baseR,baseC,window_mem] at *; omega

theorem cc_safe : isolated (cc M z) := by
  have hp : baseR M z (RV M z).1 := (right_bounds M z).get (.inl rfl) 0
  have hh : ∀ i, baseR M z i → i ≠ 1 := by
    intro i hi; simp only [baseR,window_mem,T] at hi; omega
  refine ⟨rfl,Nat.zero_ne_one,hh _ hp,Nat.zero_ne_one,?_⟩
  have hs : scope (fun i => baseR M z i ∨ i ∈ names (G M z)) (mains (RG M z) ++ zeros (G M z)) :=
    ((rightMain M z).mono (fun _ => Or.inl)).append
      (scoped_zero (.inl (.inl rfl)) (fun _ => Or.inr))
  refine hs.avoids ?_
  simp only [cc,G_names,window_mem,baseR,T]
  omega

theorem verified_safe : safe (run M z) := by
  have hf := writes_safe (Nat.zero_le _ : baseX M z 0) (F_order M z) (awayScope M z)
    (by rw [F_names]; exact List.nodup_range')
    (by intro i hi; rw [F_names,window_mem] at hi; exact not_le.mpr hi.1)
  have hg := writes_safe (.inr (.inl rfl) : baseC M z 0) (G_order M z) (backScope M z)
    (by rw [G_names]; exact List.nodup_range') (by
      intro i hi
      simp only [baseC,baseR,G_names,window_mem,T,stop,leftSize,tailL] at hi ⊢
      omega)
  have hc : safe (cc M z :: writes (back M z) (G M z)) := by
    intro c h
    rcases List.mem_cons.mp h with rfl|h
    · exact fun _ => cc_safe M z
    exact hg _ h
  intro c h
  simp only [run,List.mem_cons,List.mem_append] at h
  rcases h with rfl|rfl|rfl|h|h
  · exact fun _ => (first_safe M z).1
  · exact fun _ => (first_safe M z).2
  · exact fun h => (h rfl).elim
  · exact hf _ h
  exact hc.undo _ h


theorem centers_eq :
    targets (run M z) = x M z :: y M z :: 0 ::
      (names (F M z) ++ (window 0 (T M z)).reverse) := by
  have hu (L : List Center) : targets (undo L) = (targets L).reverse := by
    simp only [targets,Steps.undo,List.map_map,List.map_reverse]; rfl
  have hp (L R : List Center) : targets (L ++ R) = targets L ++ targets R := List.map_append
  have ht (t : Center) (L : List Center) : targets (t :: L) = t.target :: targets L := rfl
  simp only [run,ht,hp,hu,writes_targets,cx,cy,cv,cc,totalL]

theorem centers_perm :
    (targets (run M z)).Perm (0 :: window 0 (Tape.size M z)) := by
  rw [centers_eq,Tape.size,window_add,Nat.zero_add]
  refine (List.Perm.swap _ _ _ |>.cons _).trans ((List.Perm.swap _ _ _).trans ?_)
  apply List.Perm.cons
  rw [←totalR]
  exact (List.Perm.append (List.Perm.refl (x M z :: y M z :: names (F M z))) (List.reverse_perm (window 0 (T M z)))).trans List.perm_append_comm

theorem unique : (targets (run M z)).Nodup := by
  refine (centers_perm M z).symm.nodup ?_
  exact List.nodup_cons.mpr ⟨by simp [window_mem],List.nodup_range'⟩

theorem covered (i : ℕ) : i ∈ targets (run M z) ↔ i ≤ Tape.size M z := by
  rw [(centers_perm M z).mem_iff,List.mem_cons,window_mem]
  omega

theorem public_only (c : Center) (hc : c ∈ run M z) :
    c.target = 0 ↔ c = cv M z := by
  have hm : cv M z ∈ run M z := by simp [run]
  exact ⟨fun h => List.inj_on_of_nodup_map (unique M z) hc hm h,fun h => h ▸ rfl⟩

theorem private_verified :
    safe (run M z) ∧ (targets (run M z)).Nodup ∧
    (∀ i, i ∈ targets (run M z) ↔ i ≤ Tape.size M z) ∧
    (∀ c ∈ run M z, c.target = 0 ↔ c = cv M z) :=
  ⟨verified_safe M z,unique M z,covered M z,public_only M z⟩

end SmithOdd.Short.Steps
#print axioms SmithOdd.Short.Steps.private_verified
