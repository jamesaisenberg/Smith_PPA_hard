module

public import SmithOdd.GateSafe
public import SmithOdd.HubScript
public import SmithOdd.Logic

@[expose] public section

/-! A half of the reversible program first opens the second color bit,
then imposes two clauses and carries out the triangular writes. -/
namespace SmithOdd.Pairing.Net
open Block Schedule Script

def clause (f : Lit) (a b : ℕ) (i : Bool) : Spec :=
  (test,Block.neg f,(a,!i),(b,i))

def choose (C : List Spec) (b : ℕ) : Step := (b,C,stop,true)
def check (C : List Spec) (q : Spec) : Step := (0,C,q,false)

def half (C : List Spec) (f : Lit) (a b : ℕ) (G : List Gate) : List Step :=
  let q := clause f a b false
  let r := clause f a b true
  let Z := C ++ zeros G
  choose Z b :: check Z q :: check (q :: Z) r :: writes (r :: q :: C) G

variable {C : List Spec} {a b : ℕ} {f : Lit} {G : List Gate} {v : Setting} {D B : ℕ → Prop}

theorem clause_iff (v : Setting) (f : Lit) (a b : ℕ) (i : Bool) :
    eval (clause f a b i) v true = true ↔ Logic.clausePass (Block.read v f) (v a) (v b) i := by
  rcases f with ⟨x,s⟩
  simp only [eval,clause,Block.neg,test,Block.read,Logic.clausePass]
  cases v x <;> cases v a <;> cases v b <;> cases s <;> cases i <;> simp

theorem pass_cons (v : Setting) (q : Spec) (C : List Spec) :
    Pass v (q :: C) ↔ eval q v true = true ∧ Pass v C := by
  simp only [Pass,List.forall_mem_cons]

theorem half_walk (v : Setting) (C : List Spec) (f : Lit) (a b : ℕ) (G : List Gate) :
    Walk v (half C f a b G) False
      (Pass v C ∧ (v a = v b ∨ Block.read v f = true) ∧ Holds v G) := by
  let Z := C ++ zeros G
  let q := clause f a b false
  let r := clause f a b true
  have ch : Walk v [choose Z b] False (Pass v Z) := by
    simp [Walk,Before,After,At,choose,Script.guard,op,reverse,stop,eval,Block.choice]
  have ck (A : List Spec) (i : Bool) :
      Walk v [check A (clause f a b i)] (Pass v A) (Pass v (clause f a b i :: A)) := by
    simp only [Walk,Before,After,At,check,Script.guard,op,reverse,pass_cons]
    simp [eval,clause,test,and_comm]
  have hw := (ch.append (ck Z false)).append (ck (q :: Z) true)
  refine hw.append (((writes_walk v (r :: q :: C) G).left ?_).right ?_)
  · simp only [Z,q,r,pass_cons,pass_append,and_assoc]
  · simp only [q,r,pass_cons,clause_iff]
    have e : ∀ x y z, (Logic.clausePass x y z true ∧ Logic.clausePass x y z false)
        ↔ (y = z ∨ x = true) := by
      rintro (_|_) (_|_) (_|_) <;> simp [Logic.clausePass]
    rw [← e]; tauto

theorem targets_half (C : List Spec) (f : Lit) (a b : ℕ) (G : List Gate) :
    targets (half C f a b G) = b :: 0 :: 0 :: names G := by
  simp only [half,targets,List.map_cons]
  rw [← targets, writes_targets]
  rfl

theorem half_used {x : ℕ} (hx : x ∈ b :: names G) : Mentions (half C f a b G) x := by
  rcases List.mem_cons.mp hx with he|hx
  · subst x; exact ⟨check (C ++ zeros G) (clause f a b false),List.mem_cons_of_mem _ List.mem_cons_self,
      clause f a b false,List.mem_cons_self,fun h => h.2.2 rfl⟩
  · obtain ⟨t,ht,h⟩ := writes_used hx (clause f a b true :: clause f a b false :: C)
    exact ⟨t,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)),h⟩

theorem half_legal (hz : B 0) (ha : B a) (hf : B f.1) (hc : Scoped B C) (hb : ¬ B b)
    (ho : Ordered (fun x => B x ∨ x = b) G)
    (hu : (b :: names G).Nodup) (fresh : ∀ x ∈ names G, ¬ B x)
    (hBD : ∀ x, B x → D x) (he : ∀ x ∈ b :: names G, D x) :
    Legal D (half C f a b G) := by
  let W := fun x => B x ∨ x = b
  let Z := C ++ zeros G
  let q := clause f a b false
  let r := clause f a b true
  have hs (i : Bool) : Scope W (clause f a b i) := ⟨Or.inl hf, Or.inl ha,Or.inr rfl⟩
  have hwd : ∀ x, W x → D x := fun x hx => hx.elim (hBD x) fun e => he x (List.mem_cons.mpr (.inl e))
  obtain ⟨hmem,hnd⟩ := List.nodup_cons.mp hu
  have hn : ∀ x ∈ names G, D x := fun x hx => he _ (List.mem_cons_of_mem _ hx)
  have hZ : Scoped D Z := (hc.mono hBD).append (scoped_zeros hn)
  have hq : Scoped D [q] := (Scoped.single (hs false)).mono hwd
  have hw : Scoped W (r :: q :: C) :=
    (Scoped.single (hs true)).append ((Scoped.single (hs false)).append (hc.mono (fun _ => Or.inl)))
  have h0 : 0 ≠ b := fun e => hb (e ▸ hz)
  intro t ht
  simp only [half,List.mem_cons] at ht
  rcases ht with rfl|rfl|rfl|ht
  · refine ⟨⟨hBD 0 hz,hBD 0 hz,hBD 0 hz⟩,hZ,fun _ => ⟨⟨h0,h0,fun e => (h0 e).elim⟩,?_⟩⟩
    exact ((hc.mono (E := fun y => B y ∨ y ∈ names G) (fun _ => Or.inl)).append
      (scoped_zeros fun _ => Or.inr)).avoids (not_or.mpr ⟨hb,hmem⟩)
  · exact ⟨hq q List.mem_cons_self,hZ,fun h => (h rfl).elim⟩
  · exact ⟨((Scoped.single (hs true)).mono hwd) r List.mem_cons_self,hq.append hZ,fun h => (h rfl).elim⟩
  · exact writes_legal ho hw hwd hn hnd (fun x hx =>
      not_or.mpr ⟨fresh x hx,fun e => hmem (e ▸ hx)⟩) t ht

end SmithOdd.Pairing.Net
