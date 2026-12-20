module
public import SmithOdd.Pairing
public import SmithOdd.Program

/-! Soundness of the executable matching instructions, including reversal
of the first move when closing the program into a ring. -/
@[expose] public section
namespace SmithOdd.Pairing
open Network Tape

variable {u a b n : ℕ} {W : Wiring}

def Matches (n : ℕ) (W : Wiring) := (ends W).Perm (List.range n)

theorem Matches.nodup (h : Matches n W) : (ends W).Nodup :=
  h.nodup_iff.mpr List.nodup_range

theorem Matches.mem (h : Matches n W) : u ∈ ends W ↔ u < n :=
  h.mem_iff.trans List.mem_range

theorem absent (h : u ∉ ends W) : removeAt u W = W ∧ partner u W = u := by
  induction W with
  | nil => exact ⟨rfl,rfl⟩
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    change u ∉ x :: y :: ends W at h
    simp only [List.mem_cons,not_or] at h
    obtain ⟨hr,hp⟩ := ih h.2.2
    simp [partner,removeAt,List.filter,h.1,h.2.1,hp,show
      List.filter (fun (a,b) => u != a && u != b) W = W from hr]
    grind

theorem extract (hd : (ends W).Nodup) (h : u ∈ ends W) :
    ((ends W).Perm (u :: partner u W :: ends (removeAt u W))) ∧
    (∀ f, Respects W f ↔ f u = f (partner u W) ∧ Respects (removeAt u W) f) := by
  induction W with
  | nil => simp [ends] at h
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    change (x :: y :: ends W).Nodup at hd
    change u ∈ x :: y :: ends W at h
    change (x :: y :: ends W).Perm _ ∧ _
    simp only [List.nodup_cons,List.mem_cons,not_or] at hd h
    have rem : removeAt u ((x,y)::W) =
        if u = x ∨ u = y then removeAt u W else (x,y) :: removeAt u W := by
      simp [removeAt,List.filter]; grind
    rw [rem,partner]
    by_cases hx : u = x
    · subst u
      simp [(absent hd.1.2).1]
    by_cases hy : u = y
    · subst u
      simp only [hx,or_true,ite_true,beq_iff_eq,ite_false,(absent hd.2.1).1,respects_cons]
      exact ⟨List.Perm.swap _ _ _,fun _ => and_congr eq_comm Iff.rfl⟩
    · have hu : u ∈ ends W := by tauto
      obtain ⟨he,hr⟩ := ih hd.2.2 hu
      simp only [hx,hy,or_self,ite_false,beq_iff_eq,respects_cons]
      constructor
      · change (x :: y :: ends W).Perm (_ :: _ :: x :: y :: ends _)
        apply (List.Perm.cons x (.cons y he)).trans
        exact (List.perm_append_comm (l₁ := [x,y]) (l₂ := [u,partner u W])).append_right _
      · intro f; rw [hr]; tauto


theorem matching_sound (h : isMatching n W = true) : Matches n W := by
  have he : (ends W).length = n ∧ ∀ i ∈ List.range n, i ∈ ends W := by
    simpa [isMatching, ends] using h
  exact ((List.nodup_range.subperm he.2).perm_of_length_le (by simp [he.1])).symm

theorem partner_mem (h : u ∈ ends W) :
    (u,partner u W) ∈ W ∨ (partner u W,u) ∈ W := by
  induction W with
  | nil => simp [ends] at h
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    change u ∈ x :: y :: ends W at h
    simp only [List.mem_cons,partner,beq_iff_eq,Prod.mk.injEq] at *
    split_ifs <;> grind

theorem partner_of_mem (hd : (ends W).Nodup) (h : (a,b) ∈ W ∨ (b,a) ∈ W) :
    partner a W = b := by
  induction W with
  | nil => simp at h
  | cons e W ih =>
    obtain ⟨x,y⟩ := e
    change (x :: y :: ends W).Nodup at hd
    simp only [List.nodup_cons, List.mem_cons, not_or,Prod.mk.injEq] at hd h
    by_cases hr : (a,b) ∈ W ∨ (b,a) ∈ W
    · have ha : a ∈ ends W := by
        rcases hr with hr|hr
        · exact List.mem_flatMap.mpr ⟨_,hr,by simp⟩
        · exact List.mem_flatMap.mpr ⟨_,hr,by simp⟩
      have hx : a ≠ x := by grind
      have hy : a ≠ y := by grind
      simp [partner,hx,hy,ih hd.2.2 hr]
    · simp only [partner,beq_iff_eq]
      grind

theorem step_aux (hw : Matches n W) (hl : legal W (a,b) = true) :
    let x := partner 0 W
    let E := removeAt a (removeAt 0 W)
    (ends W).Perm (0 :: x :: a :: b :: ends E) ∧
    (∀ f, Respects W f ↔ Respects ((0,x)::(a,b)::E) f) := by
  simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hl
  obtain ⟨⟨⟨ha,hb⟩,hne⟩,hab⟩ := hl
  have hma : a ∈ ends W := by
    by_contra hn
    exact hne ((absent hn).2.symm.trans hab)
  have hm0 : 0 ∈ ends W := hw.mem.mpr (by have := hw.mem.mp hma; omega)
  have hpair := partner_mem hma
  rw [hab] at hpair
  obtain ⟨h0,hf⟩ := extract hw.nodup hm0
  have hd := (List.nodup_cons.mp (List.nodup_cons.mp (h0.nodup_iff.mp hw.nodup)).2).2
  have hp : (a,b) ∈ removeAt 0 W ∨ (b,a) ∈ removeAt 0 W := by
    simp [removeAt,ha.symm,hb.symm,hpair]
  have hma' : a ∈ ends (removeAt 0 W) := by
    rcases hp with hp|hp
    · exact List.mem_flatMap.mpr ⟨_,hp,by simp⟩
    · exact List.mem_flatMap.mpr ⟨_,hp,by simp⟩
  obtain ⟨he,hr⟩ := extract hd hma'
  rw [partner_of_mem hd hp] at he hr
  exact ⟨h0.trans (.cons _ (.cons _ he)),fun f => by rw [hf,hr,respects_cons,respects_cons]⟩

theorem legal_step (hw : Matches n W) (hl : legal W (a,b) = true) :
    Matches n (step W (a,b)) ∧ Change 0 a W (step W (a,b)) ∧
    Change 0 (partner 0 W) (step W (a,b)) W := by
  obtain ⟨he,hr⟩ := step_aux hw hl
  have hd := he.nodup_iff.mp hw.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at hd
  have hf (e : ℕ × ℕ) (h : e ∈ removeAt a (removeAt 0 W)) :
      e.1 ≠ 0 ∧ e.1 ≠ a ∧ e.1 ≠ partner 0 W ∧
      e.2 ≠ 0 ∧ e.2 ≠ a ∧ e.2 ≠ partner 0 W := by
    have h1 : e.1 ∈ ends (removeAt a (removeAt 0 W)) :=
      List.mem_flatMap.mpr ⟨e,h,by simp⟩
    have h2 : e.2 ∈ ends (removeAt a (removeAt 0 W)) :=
      List.mem_flatMap.mpr ⟨e,h,by simp⟩
    grind
  have fw : Change 0 a ((0,partner 0 W)::(a,b)::removeAt a (removeAt 0 W)) (step W (a,b)) :=
    pivot (by grind) (by grind) (by grind) (by grind) (by grind)
      fun e h => by have := hf e h; tauto
  have bw : Change 0 (partner 0 W) (step W (a,b))
      ((0,partner 0 W)::(a,b)::removeAt a (removeAt 0 W)) :=
    pivot (by grind) (by grind) (by grind) (by grind) (by grind)
      fun e h => by have := hf e h; tauto
  refine ⟨?_,⟨fw.ne,?_,?_⟩,⟨bw.ne,?_,bw.anchor⟩⟩
  · exact (List.Perm.cons 0 (List.Perm.swap _ _ _)).trans (he.symm.trans hw)
  · intro f
    simp only [fw.move,hr]
  · exact fun f q c hc h => fw.anchor f q c hc ((hr _).mp h)
  · intro f
    exact (hr f).trans (bw.move f)

def stateAt (W : Wiring) (cmds : Wiring) (i : ℕ) := (cmds.take i).foldl step W
def target (cmds : Wiring) (i : ℕ) := (cmds[i]?.getD (0,0)).1

theorem trace_spec {cmds : Wiring} (hw : Matches n W) (hl : legalWord W cmds = true) :
    (∀ i, Matches n (stateAt W cmds i)) ∧
    (∀ i < cmds.length, Change 0 (target cmds i) (stateAt W cmds i) (stateAt W cmds (i+1))) := by
  induction cmds generalizing W with
  | nil => simp [stateAt,hw]
  | cons cmd rest ih =>
    obtain ⟨a,b⟩ := cmd
    rw [legalWord,Bool.and_eq_true] at hl
    obtain ⟨h1,h2,_⟩ := legal_step hw hl.1
    obtain ⟨hm,hc⟩ := ih h1 hl.2
    constructor
    · rintro (_|i)
      · exact hw
      · exact hm i
    · rintro (_|i) h
      · exact h2
      · simpa [stateAt,target] using hc i (by simpa using h)

variable {cmds : Wiring} {first last : Wire}

theorem legal_append (W cmds tail : Wiring) :
    legalWord W (cmds ++ tail) = (legalWord W cmds && legalWord (cmds.foldl step W) tail) := by
  induction cmds generalizing W with
  | nil => simp [legalWord]
  | cons c cs ih => simp [legalWord,ih,Bool.and_assoc]

theorem program (hw : Matches n W) (hl : legalWord W (first :: (cmds ++ [last])) = true)
    (hx : last.1 = partner 0 W) :
    Program 0 (partner 0 W) (target cmds) cmds.length (stateAt (step W first) cmds)
      W (step (cmds.foldl step (step W first)) last) := by
  obtain ⟨a,b⟩ := first
  obtain ⟨c,d⟩ := last
  simp only [legalWord,legal_append,Bool.and_eq_true,and_true] at hl
  obtain ⟨hm,_,hfirst⟩ := legal_step hw hl.1
  obtain ⟨hstates,hchanges⟩ := trace_spec hm hl.2.1
  refine ⟨hfirst,hchanges,?_⟩
  have hf := hstates cmds.length
  simp only [stateAt,List.take_length] at hf ⊢
  exact (show c = partner 0 W from hx) ▸ (legal_step hf hl.2.2).2.1

/-- A successful traversal certifies connectivity in the cut definition. -/
theorem follow_color {f : Color ℕ} {A : Wiring} (h : Respects A f) (k : ℕ) :
    f k = f (partner k A) := by
  by_cases hk : k ∈ ends A
  · rcases partner_mem hk with he|he
    · exact h _ he
    · exact (h _ he).symm
  · rw [(absent hk).2]

theorem follow_mono {f : Color ℕ} {A B : Wiring} (hA : Respects A f) (hB : Respects B f)
    {k l i : ℕ} (hi : i ∈ follow A B k l) : f k = f i := by
  induction l generalizing A B k with
  | zero => simp [follow] at hi; rw [hi]
  | succ l ih =>
    rw [follow,List.mem_cons] at hi
    rcases hi with rfl|hi
    · rfl
    · exact (follow_color hA k).trans (ih hB hA hi)

def Passes (n : ℕ) (A B : Wiring) :=
  ∀ f, Respects A f → Respects B f → ∀ i < n, f i = f 0

theorem oneCircuit_sound {A B : Wiring} (h : oneCircuit n A B = true) : Passes n A B := by
  intro f hA hB i hi
  simp only [oneCircuit,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact (follow_mono hA hB (List.mem_of_mem_take (h.2 i (List.mem_range.mpr hi)))).symm

end SmithOdd.Pairing
