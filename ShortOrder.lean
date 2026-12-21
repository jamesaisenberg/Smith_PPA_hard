module

public import ShortTape
public import SmithOdd.LeafScope

@[expose] public section

/-! Numbering and ordering lemmas adapted from the original SmithOdd.LeafScope
(Aisenberg, Apache 2.0), with two controls, dart fields and signed writes. -/
namespace SmithOdd.Short.Tape
open Cslib.Complexity Undirected Pairing Pairing.Schedule Pairing.Block Pairing.Net
open Pairing.Record (window_add names_append field names_field Within ordered_field)
open Undirected.Book (port ordered_one)

variable (M : Networks) (z : Known)

def tailL := width z.val + width z.val + M.left.k z + 2
def tailR := 1 + width z.val + width z.val + width z.val + M.right.k z
def baseL (i : ℕ) := i ≤ T M z
def baseR (i : ℕ) := i = 0 ∨ i ∈ window (T M z) (spanR M z)
def baseX (i : ℕ) := i ≤ y M z
def baseC (i : ℕ) := i = 1 ∨ baseR M z i
def domain (i : ℕ) := i ≤ T M z + spanR M z

theorem stamp_names : names (stamp M z) = window (stop M z) 2 := rfl

theorem lg_names : names (LG M z) = window (0 + leftSize z.val) (M.left.k z + 2) := by
  rw [LG,names_append,DL,(M.left.realizes z).targets,stamp_names,window_add]; rfl

theorem rg_names : names (RG M z) = window (T M z + rightSize z.val) (M.right.k z) :=
  (M.right.realizes z).targets _

theorem G_names : names (G M z) = window 1 (tailL M z) := by
  simp only [G,G0,names_append,names_field,lg_names,tailL,window_add,leftSize,
    Nat.zero_add,List.append_assoc,Nat.add_assoc]

theorem F_names : names (F M z) = window (y M z) (tailR M z) := by
  have ht : names [thirdGate M z] = window (y M z) 1 := rfl
  simp only [F,F0,names_append,names_field,ht,rg_names,tailR,window_add,rightSize,
    y,← Nat.add_assoc,List.append_assoc]

theorem totalL : 1 :: names (G M z) = window 0 (T M z) := by
  have h : T M z = 1 + tailL M z := by simp [T,stop,leftSize,tailL,Nat.add_assoc]
  rw [G_names,h,window_add]; rfl

theorem totalR : x M z :: y M z :: names (F M z) = window (T M z) (spanR M z) := by
  have h : spanR M z = 1 + (1 + tailR M z) := by
    simp [spanR,rightSize,tailR]; omega
  rw [F_names,h,window_add,window_add]; rfl

theorem left_bounds : Within (baseL M z) (DL M z).2 := by
  intro l hl
  have h := (M.left.realizes z).bounded 0 l hl
  simp only [baseL,T,stop,List.mem_cons,window_mem] at h ⊢; omega

theorem right_bounds : Within (baseR M z) (DR M z).2 := by
  intro l hl
  exact List.mem_cons.mp ((M.right.realizes z).bounded _ l hl)

theorem lg_order : Ordered (fun i => i ∈ 0 :: window 0 (leftSize z.val)) (LG M z) := by
  let B := fun i => i ∈ 0 :: window 0 (leftSize z.val) ∨ i ∈ names (DL M z).1
  have hd : Within B (DL M z).2 := by
    intro l hl
    have h := (M.left.realizes z).bounded 0 l hl
    simp only [B,DL,(M.left.realizes z).targets,window_add,List.mem_cons,List.mem_append] at h ⊢
    tauto
  have hp (i : ℕ) := hd.get (.inl List.mem_cons_self) i
  refine ((M.left.realizes z).ordered 0).append ?_
  let g : Gate := (A M z,port (DL M z) 1,port (DL M z) 1)
  let h : Gate := (T M z,port (DL M z) 2,port (DL M z) 2)
  change Ordered B ([g] ++ [h])
  exact (ordered_one ⟨hp 1,hp 1⟩).append (ordered_one ⟨.inl (hp 2),.inl (hp 2)⟩)

theorem G_order : Ordered (baseC M z) (G M z) := by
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
    window_mem,leftSize] at hi ⊢
  omega

theorem F_order : Ordered (baseX M z) (F M z) := by
  let o := T M z + 3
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
    (((M.right.realizes z).ordered (T M z)).mono ?_)
  all_goals
    intro i hi
    simp only [B,baseX,y,names_append,names_field,List.mem_cons,List.mem_append,
      window_mem,rightSize,List.not_mem_nil,or_false,show names [thirdGate M z] = [T M z+3] from rfl] at hi ⊢
    omega

end SmithOdd.Short.Tape
