module
public import SmithOdd.GateWalk

/-! The guard for a gate can inspect earlier equations and later
zero tests, but never the gate's own target. -/
@[expose] public section
namespace SmithOdd.Pairing.Net
open Block Schedule Script

def Scoped (B : ℕ → Prop) (C : List Spec) := ∀ c ∈ C, Scope B c
def Legal (D : ℕ → Prop) (L : List Step) := ∀ t ∈ L, Script.legal D t

variable {B E D : ℕ → Prop} {G H : List Gate} {g : Gate} {C T : List Spec}
    {L M : List Step} {x : ℕ}

theorem Scoped.mono (h : Scoped B C) (f : ∀ x, B x → E x) : Scoped E C := by
  intro c hc
  obtain ⟨ha,hb,hd⟩ := h c hc
  exact ⟨f _ ha,f _ hb,f _ hd⟩

theorem Scoped.avoids (h : Scoped B C) (hx : ¬ B x) (c : Spec) (hc : c ∈ C) :
    Grid.Avoids c x := by
  obtain ⟨ha,hb,hd⟩ := h c hc
  exact ⟨fun e => hx (e ▸ ha), fun e => hx (e ▸ hb), fun e => hx (e ▸ hd)⟩

theorem Scoped.append (h : Scoped B C) (k : Scoped B T) : Scoped B (C ++ T) :=
  fun c hc => (List.mem_append.mp hc).elim (h c) (k c)

theorem Scoped.single {c : Spec} (h : Scope B c) : Scoped B [c] := by
  intro a ha; rwa [List.mem_singleton.mp ha]

theorem scoped_zeros (h : ∀ x ∈ names G, B x) : Scoped B (zeros G) := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  exact ⟨h x hx,h x hx,h x hx⟩

theorem Legal.undo (h : Legal D L) : Legal D (Script.undo L) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact h t (List.mem_reverse.mp ht)

theorem Legal.append (h : Legal D L) (k : Legal D M) : Legal D (L ++ M) :=
  fun t ht => (List.mem_append.mp ht).elim (h t) (k t)

theorem Ordered.mono (h : Ordered B G) (f : ∀ x, B x → E x) : Ordered E G := by
  intro P g R he
  obtain ⟨ha,hb⟩ := h P g R he
  exact ⟨ha.imp_left (f _),hb.imp_left (f _)⟩

theorem Ordered.head (h : Ordered B (g :: G)) : Inputs B g := by
  simpa [Inputs,names] using h [] g G rfl

theorem Ordered.tail (h : Ordered B (g :: G)) :
    Ordered (fun x => B x ∨ x = g.1) G := by
  intro P a R he
  simpa only [Inputs,names,List.map_cons,List.mem_cons,or_assoc] using
    h (g :: P) a R (by rw [he]; rfl)

theorem Ordered.append (h : Ordered B G) (k : Ordered (fun x => B x ∨ x ∈ names G) H) :
    Ordered B (G ++ H) := by
  induction G generalizing B with
  | nil => simpa [names] using k
  | cons g R ih =>
    have ht := ih h.tail (by simpa only [names,List.map_cons,List.mem_cons,or_assoc] using k)
    rintro (_|⟨p,P⟩) a U he
    · obtain ⟨rfl,_⟩ := List.cons.inj he
      simpa [Inputs,names] using h.head
    · obtain ⟨rfl,hr⟩ := List.cons.inj he
      simpa only [Inputs,names,List.map_cons,List.mem_cons,or_assoc] using ht P a U hr

theorem Ordered.scoped (h : Ordered B G) (hb : ∀ x, B x → D x)
    (hn : ∀ x ∈ names G, D x) : Scoped D (eqs G) := by
  intro c hc
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
  obtain ⟨P,R,he⟩ := List.append_of_mem hg
  obtain ⟨ha,hc⟩ := h P g R he
  have f : ∀ x, (B x ∨ x ∈ names P) → D x :=
    fun x hx => hx.elim (hb x) fun u => hn x (by simp only [he,names,List.map_append]; exact List.mem_append_left _ u)
  exact ⟨f _ ha,f _ hc,hn _ (List.mem_map_of_mem hg)⟩

theorem writes_legal (ho : Ordered B G) (hc : Scoped B C)
    (hb : ∀ x, B x → D x) (hn : ∀ x ∈ names G, D x)
    (hu : (names G).Nodup) (hf : ∀ x ∈ names G, ¬ B x) : Legal D (writes C G) := by
  induction G generalizing B C with
  | nil => simp [Legal,writes]
  | cons g R ih =>
    change (g.1 :: names R).Nodup at hu
    obtain ⟨hmem,hnd⟩ := List.nodup_cons.mp hu
    have hg : D g.1 := hn _ List.mem_cons_self
    have hbg : ¬ B g.1 := hf _ List.mem_cons_self
    have hr : ∀ x ∈ names R, D x := fun _ hx => hn _ (List.mem_cons_of_mem _ hx)
    obtain ⟨ha,hb'⟩ := ho.head
    rw [writes]
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · refine ⟨⟨hb _ ha,hb _ hb',hg⟩,(hc.mono hb).append (scoped_zeros hr),fun _ =>
        ⟨⟨?_,?_,fun _ => ⟨rfl,rfl⟩⟩,?_⟩⟩
      · exact fun e => hbg ((show g.2.1.1 = g.1 from e) ▸ ha)
      · exact fun e => hbg ((show g.2.2.1 = g.1 from e) ▸ hb')
      · exact ((hc.mono (E := fun y => B y ∨ y ∈ names R) (fun _ => Or.inl)).append
          (scoped_zeros fun _ => Or.inr)).avoids (not_or.mpr ⟨hbg,hmem⟩)
    · apply ih ho.tail _ _ hr hnd _ t ht
      · exact (hc.mono (fun _ => Or.inl)).append
          (Scoped.single ⟨Or.inl ha,Or.inl hb',Or.inr rfl⟩)
      · exact fun x hx => hx.elim (hb x) (fun e => e.symm ▸ hg)
      · exact fun x hx => not_or.mpr ⟨hf x (List.mem_cons_of_mem _ hx),fun e => hmem (e ▸ hx)⟩

theorem writes_used (hx : x ∈ names G) (C : List Spec) : Mentions (writes C G) x := by
  induction G generalizing C with
  | nil => contradiction
  | cons g R ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨send C g R,List.mem_cons_self,equation g,List.mem_cons_self,fun h => h.2.2 rfl⟩
    · obtain ⟨t,ht,h⟩ := ih hx (C ++ [equation g])
      exact ⟨t,List.mem_cons_of_mem _ ht,h⟩

end SmithOdd.Pairing.Net
