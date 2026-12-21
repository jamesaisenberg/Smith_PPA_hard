module

public import SmithOdd.Half

@[expose] public section

/-! Only the two flag tests can give public changes in one half. -/
namespace SmithOdd.Pairing.Script
open Block Schedule
variable {L M : List Step} {t : Step} {i : ℕ} {v : Setting} {x : ℕ}

theorem public_cons : Public (t :: L) i v ↔
    (i = 0 ∧ bit t = 0 ∧ Difference v t) ∨ ∃ j, Public L j v ∧ i = j+1 := by
  constructor
  · rintro ⟨(_ | ⟨p,P⟩),a,R,h,rfl,hb,hd⟩
    · obtain ⟨rfl,_⟩ := List.cons.inj h
      exact Or.inl ⟨rfl,hb,hd⟩
    obtain ⟨_,he⟩ := List.cons.inj h
    exact Or.inr ⟨P.length,⟨P,a,R,he,rfl,hb,hd⟩,rfl⟩
  · rintro (⟨rfl,hb,hd⟩|⟨_,⟨P,a,R,rfl,rfl,hb,hd⟩,rfl⟩)
    · exact ⟨[],t,L,rfl,rfl,hb,hd⟩
    exact ⟨t :: P,a,R,rfl,rfl,hb,hd⟩

theorem public_append : Public (L ++ M) i v ↔
    Public L i v ∨ ∃ j, Public M j v ∧ i = L.length+j := by
  induction L generalizing i with
  | nil =>
    have no : ¬ Public [] i v := by rintro ⟨_,_,_,e,_⟩; simp at e
    simp [no]
  | cons t L ih =>
    simp only [List.cons_append,public_cons,ih,List.length_cons]
    constructor
    · rintro (h|⟨j,h|⟨k,hk,rfl⟩,rfl⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨j,h,rfl⟩)
      · exact .inr ⟨k,hk,by omega⟩
    rintro ((h|⟨j,h,rfl⟩)|⟨k,hk,rfl⟩)
    · exact .inl h
    · exact .inr ⟨j,.inl h,rfl⟩
    · exact .inr ⟨_,.inr ⟨k,hk,rfl⟩,by omega⟩

@[simp] theorem undo_undo (L : List Step) : undo (undo L) = L := by
  have e : flip ∘ flip = id := by
    funext t; simp [Function.comp,flip,bit,guard,op,reverse]
  simp [undo,List.map_reverse,List.map_map,e]

theorem Public.reverse (h : Public L i v) : ∃ j, Public (undo L) j v ∧ j+i+1 = L.length := by
  obtain ⟨P,t,R,rfl,rfl,hb,hd⟩ := h
  refine ⟨(undo R).length,⟨undo R,flip t,undo P,?_,rfl,hb,?_⟩,?_⟩
  · simp [undo]
  · simpa only [Difference,before_flip,after_flip,iff_comm (a := After v t)] using hd
  · simp [undo]; omega

theorem public_undo : Public (undo L) i v ↔ ∃ j, Public L j v ∧ i+j+1 = L.length := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := h.reverse
    rw [undo_undo] at hj
    simp only [undo,List.length_map,List.length_reverse] at he
    exact ⟨j,hj,by omega⟩
  rintro ⟨j,hj,he⟩
  obtain ⟨k,hk,hl⟩ := hj.reverse
  rwa [show i = k by omega]

theorem Mentions.undo (h : Mentions L x) : Mentions (Script.undo L) x := by
  obtain ⟨t,ht,hn⟩ := h
  exact ⟨flip t,List.mem_map_of_mem (List.mem_reverse.mpr ht),hn⟩

theorem Mentions.left (h : Mentions L x) : Mentions (L ++ M) x := by
  obtain ⟨t,ht,hn⟩ := h
  exact ⟨t,List.mem_append_left _ ht,hn⟩

theorem Mentions.right (h : Mentions M x) : Mentions (L ++ M) x := by
  obtain ⟨t,ht,hn⟩ := h
  exact ⟨t,List.mem_append_right _ ht,hn⟩

end SmithOdd.Pairing.Script

namespace SmithOdd.Pairing.Net
open Block Schedule Script

variable {C : List Spec} {a b i : ℕ} {f : Lit} {G : List Gate} {v : Setting}

theorem check_diff (v : Setting) (C : List Spec) (f : Lit) (a b : ℕ) (j : Bool) :
    Difference v (check C (clause f a b j)) ↔
      Pass v C ∧ ¬ Logic.clausePass (Block.read v f) (v a) (v b) j := by
  have he : eval (clause f a b j) v false = true := by simp [eval,clause,test]
  simp only [Difference,Before,After,At,check,Script.guard,op,Script.reverse,he,
    Bool.not_false,clause_iff]; tauto

def pos (j : Bool) := if j then 2 else 1

theorem half_public (hb : b ≠ 0) (hg : 0 ∉ names G) :
    Public (half C f a b G) i v ↔
      ∃ j, i = pos j ∧ Pass v C ∧ (∀ x ∈ names G, v x = false) ∧
        (j = true → Logic.clausePass (Block.read v f) (v a) (v b) false) ∧
        ¬ Logic.clausePass (Block.read v f) (v a) (v b) j := by
  have no (k : ℕ) (T : List Spec) : ¬ Public (writes T G) k v := by
    rintro ⟨P,t,R,h,_,ht,_⟩
    apply hg
    rw [← writes_targets T,h,targets,List.map_append,List.map_cons,ht]
    exact List.mem_append_cons_self
  have ne : bit (choose (C ++ zeros G) b) ≠ 0 := hb
  have ct (Z : List Spec) (q : Spec) : bit (check Z q) = 0 := rfl
  simp only [half,public_cons,ne,ct,no,check_diff,pass_append,pass_zeros,pass_cons,clause_iff,
    false_and,and_false,true_and,false_or,or_false,exists_false]
  constructor
  · rintro ⟨k,(⟨rfl,⟨hc,hz⟩,hf⟩|⟨j,⟨rfl,⟨hp,hc,hz⟩,hf⟩,rfl⟩),rfl⟩
    · exact ⟨false,rfl,hc,hz,by simp,hf⟩
    · exact ⟨true,rfl,hc,hz,fun _ => hp,hf⟩
  rintro ⟨(_|_),rfl,hc,hz,hp,hf⟩
  · exact ⟨0,.inl ⟨rfl,⟨hc,hz⟩,hf⟩,rfl⟩
  · exact ⟨1,.inr ⟨0,⟨rfl,⟨hp rfl,hc,hz⟩,hf⟩,rfl⟩,rfl⟩

end SmithOdd.Pairing.Net
