module

public import SmithOdd.LeafSteps

@[expose] public section

/-! The intervals of write targets, including the two selector controls
and the gate used in the four-clause test. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def tailL := size z.val + size z.val + M.left.k z + 3
def tailR := 1 + size z.val + size z.val + size z.val + M.right.k z
def baseL (i : ℕ) := i ≤ spanL M z
def baseR (i : ℕ) := i = 0 ∨ i ∈ window (spanL M z) (spanR M z)
def baseX (i : ℕ) := i ≤ y M z
def baseC (i : ℕ) := i = 1 ∨ baseR M z i
def domain (i : ℕ) := i ≤ spanL M z + spanR M z

theorem stamp_names : names (stamp M z) = window (stop M z) 3 := rfl

theorem lg_names : names (LG M z) = window (0 + leftWidth z.val) (M.left.k z + 3) := by
  rw [LG,names_append,DL,(M.left.realizes z).targets,stamp_names,window_add]; rfl

theorem rg_names : names (RG M z) = window (spanL M z + rightWidth z.val) (M.right.k z) :=
  (M.right.realizes z).targets _

theorem copyL_names : names (copyL M z) = window 1 (tailL M z) := by
  simp only [copyL,names_append,names_field,lg_names,tailL,window_add,leftWidth,
    Nat.zero_add,List.append_assoc,Nat.add_assoc]

theorem copyR_names : names (copyR M z) = window (y M z) (tailR M z) := by
  have ht : names [thirdGate M z] = window (y M z) 1 := rfl
  simp only [copyR,names_append,names_field,ht,rg_names,tailR,window_add,rightWidth,
    y,← Nat.add_assoc,List.append_assoc]

theorem totalL : 1 :: names (copyL M z) = window 0 (spanL M z) := by
  have h : spanL M z = 1 + tailL M z := by simp [spanL,stop,leftWidth,tailL,Nat.add_assoc]
  rw [copyL_names,h,window_add]; rfl

theorem totalR : x M z :: y M z :: names (copyR M z) = window (spanL M z) (spanR M z) := by
  have h : spanR M z = 1 + (1 + tailR M z) := by
    simp [spanR,rightWidth,tailR]; omega
  rw [copyR_names,h,window_add,window_add]; rfl

theorem targets_program : targets (program M z) =
    x M z :: y M z :: 0 :: (names (copyR M z) ++ (window 0 (spanL M z)).reverse) := by
  have hu (L : List Step) : targets (undo L) = (targets L).reverse := by
    simp only [targets,Script.undo,List.map_map,List.map_reverse]; rfl
  have hp (L R : List Step) : targets (L ++ R) = targets L ++ targets R := List.map_append
  have ht (t : Step) (L : List Step) : targets (t :: L) = bit t :: targets L := rfl
  simp only [program,rest,ht,hp,hu,backSteps,forwardWrites,writes_targets,first,pivot,publicStep,
    bit,check,choose,totalL]

theorem program_vars : vars (program M z) =
    window (spanL M z) (spanR M z) ++ (window 0 (spanL M z)).reverse := by
  have hf (o k : ℕ) : Grid.hiddenIds (window o k) = window o k := by
    apply List.filter_eq_self.mpr
    intro i h; have := window_mem.mp h; simp; omega
  rw [vars,targets_program,Grid.hiddenIds]
  have e : ∀ (i j : ℕ) (L : List ℕ), (i :: j :: 0 :: L).filter (· != 0) =
      (i :: j :: L).filter (· != 0) := by simp [List.filter_cons]
  rw [e]
  change Grid.hiddenIds ((x M z :: y M z :: names (copyR M z)) ++ (window 0 (spanL M z)).reverse) = _
  rw [totalR,Grid.hiddenIds,List.filter_append,List.filter_reverse]
  exact congrArg₂ List.append (hf _ _) (congrArg List.reverse (hf _ _))

theorem unique : (vars (program M z)).Nodup := by
  rw [program_vars,List.nodup_append]
  refine ⟨List.nodup_range',by simp [window,List.nodup_range'],?_⟩
  intro i hi j hj e; subst j
  rw [List.mem_reverse] at hj
  simp only [window_mem] at hi hj; omega

theorem target_mem (i : ℕ) : i ∈ 0 :: targets (program M z) ↔ domain M z i := by
  rw [List.mem_cons,targets_program]
  simp only [domain,List.mem_cons,List.mem_append,List.mem_reverse,window_mem,copyR_names,x,y]
  have h : spanR M z = 2 + tailR M z := by unfold spanR tailR rightWidth; omega
  omega

theorem left_bounds : Within (baseL M z) (DL M z).2 := by
  intro l hl
  have h := (M.left.realizes z).bounded 0 l hl
  simp only [baseL,spanL,stop,List.mem_cons,window_mem] at h ⊢; omega

theorem right_bounds : Within (baseR M z) (DR M z).2 := by
  intro l hl
  exact List.mem_cons.mp ((M.right.realizes z).bounded _ l hl)

theorem ordered_one {B : ℕ → Prop} {g : Gate} (h : Inputs B g) : Ordered B [g] := by
  rintro (_|⟨p,P⟩) a R he
  · obtain ⟨rfl,_⟩ := List.cons.inj he
    simpa [Inputs,names] using h
  simp at he

theorem lg_order : Ordered (fun i => i ∈ 0 :: window 0 (leftWidth z.val)) (LG M z) := by
  let B := fun i => i ∈ 0 :: window 0 (leftWidth z.val) ∨ i ∈ names (DL M z).1
  have hd : Within B (DL M z).2 := by
    intro l hl
    have h := (M.left.realizes z).bounded 0 l hl
    simp only [B,DL,(M.left.realizes z).targets,window_add,List.mem_cons,List.mem_append] at h ⊢
    tauto
  have hp (i : ℕ) := hd.get (.inl List.mem_cons_self) i
  refine ((M.left.realizes z).ordered 0).append ?_
  let g : Gate := (A M z,port (DL M z) 1,port (DL M z) 1)
  let h : Gate := (T M z,port (DL M z) 2,port (DL M z) 2)
  let j : Gate := (spanL M z,(A M z,false),(T M z,false))
  change Ordered B (([g] ++ [h]) ++ [j])
  exact ((ordered_one ⟨hp 1,hp 1⟩).append (ordered_one ⟨.inl (hp 2),.inl (hp 2)⟩)).append
    (ordered_one ⟨.inr List.mem_cons_self,.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩)

theorem LC_scope : Scoped (baseL M z) (LC M z) := by
  have hp := (left_bounds M z).get (by simp [baseL]) 0
  refine (Scoped.single (c := requireOne (port (DL M z) 0)) ⟨hp,hp,hp⟩).append ?_
  apply Ordered.scoped (lg_order M z)
  · intro i hi; simp only [baseL,List.mem_cons,window_mem,spanL,stop] at hi ⊢; omega
  · intro i hi; simp only [baseL,lg_names,window_mem,spanL,stop] at hi ⊢; omega

theorem RC_scope : Scoped (baseR M z) (RC M z) := by
  have hp := (right_bounds M z).get (.inl rfl) 0
  refine (Scoped.single (c := requireOne (port (DR M z) 0)) ⟨hp,hp,hp⟩).append ?_
  apply Ordered.scoped ((M.right.realizes z).ordered (spanL M z))
  · intro i hi; simp only [baseR,List.mem_cons,window_mem,spanR] at hi ⊢; omega
  · intro i hi
    rw [(M.right.realizes z).targets] at hi
    simp only [baseR,window_mem,spanR] at hi ⊢; omega

theorem copyL_order : Ordered (baseC M z) (copyL M z) := by
  have hz : baseC M z 0 := .inr (.inl rfl)
  have hc : baseC M z 1 := .inl rfl
  have h := (right_bounds M z).mono (E := baseC M z) (fun _ => Or.inr)
  have ha : Within (baseC M z) (ra M z) :=
    fun _ hl => h _ (List.mem_of_mem_drop (List.mem_of_mem_take hl))
  have hb : Within (baseC M z) (rb M z) :=
    fun _ hl => h _ (List.mem_of_mem_drop (List.mem_of_mem_drop hl))
  refine ((ordered_field hz hc ha).append ((ordered_field hz hc hb).mono
    (fun _ => Or.inl))).append ((lg_order M z).mono ?_)
  intro i hi
  simp only [baseC,baseR,names_append,names_field,List.mem_cons,List.mem_append,
    window_mem,leftWidth] at hi ⊢
  omega

theorem copyR_order : Ordered (baseX M z) (copyR M z) := by
  let o := spanL M z + 3
  let B := fun i => baseX M z i ∨ i ∈ names [thirdGate M z]
  have h0 : B 0 := .inl (Nat.zero_le _)
  have h1 : baseX M z (x M z) := by unfold baseX x y; omega
  have h2 : baseX M z (y M z) := le_rfl
  have h3 : B o := .inr List.mem_cons_self
  have h := (left_bounds M z).mono (E := B) (by
    intro i hi; left; unfold baseX y; unfold baseL at hi; omega)
  have ha : Within B (la M z) :=
    fun _ hl => h _ (List.mem_of_mem_drop (List.mem_of_mem_take hl))
  have hb : Within B (lb M z) :=
    fun _ hl => h _ (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hl)))
  have hd : Within B (lc M z) :=
    fun _ hl => h _ (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_drop hl)))
  have ht : Ordered (baseX M z) [thirdGate M z] := ordered_one ⟨h1,h2⟩
  have q : B (x M z) := .inl h1
  have u : B (y M z) := .inl h2
  refine (((ht.append (ordered_field h0 h3 ha)).append ((ordered_field h0 q hb).mono ?_)).append
    ((ordered_field h0 u hd).mono ?_)).append
    (((M.right.realizes z).ordered (spanL M z)).mono ?_)
  all_goals
    intro i hi
    simp only [B,baseX,y,names_append,names_field,List.mem_cons,List.mem_append,
      window_mem,rightWidth,List.not_mem_nil,or_false,show names [thirdGate M z] = [spanL M z+3] from rfl] at hi ⊢
    omega

end SmithOdd.Undirected.Book
