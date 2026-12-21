module

public import Boundaries

@[expose] public section
/-! Fill an idle block, a signal at a time. For blocks not reading
the target, a single color works in every program state. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Short.Tape

def ReadOK (i : ℕ) (v : Color ℕ) (h f : Color ℕ) (s : Read) :=
  if s.2.1 = i then ∀ k ∈ group s, f k = h k else Respects (raw v s) f

def Stitched (x n : ℕ) (f : Color ℕ) (a b : Bool) :=
  f x = a ∧ f (x+6*n-1) = b ∧ ∀ k < 3*n-1, f (x+2*k+1) = f (x+2*k+2)

variable {i x n : ℕ} {v h f : Color ℕ} {a b c : Bool} {s : Read}

theorem ReadOK.congr (he : ReadOK i v h f s) {g : Color ℕ}
    (hh : ∀ k ∈ group s, g k = f k) : ReadOK i v h g s := by
  unfold ReadOK at *
  split at he <;> simp only [*,↓reduceIte]
  · exact fun k hk => (hh k hk).trans (he k hk)
  · exact (Pairing.respects_congr (fun k hk => hh k
      ((Schedule.Grid.signal_ends ..).mem_iff.mp hk))).mpr he

theorem one_fill (v : Color ℕ) (he : One i h s a b) :
    ∃ f, ReadOK i v h f s ∧ Stitched s.1 1 f a b := by
  unfold One at he
  split at he
  · rename_i hi
    refine ⟨h,by simp [ReadOK,hi],he.1.symm,?_,?_⟩
    · simpa using he.2.2.2.symm
    · intro k hk
      interval_cases k
      · exact he.2.1
      · exact he.2.2.1
  · rename_i hi
    subst b
    exact ⟨fun _ => a,by simp [ReadOK,hi,Respects],rfl,rfl,fun _ _ => rfl⟩

def PatchOK (i : ℕ) (v h f : Color ℕ) (A : List Read) := ∀ s ∈ A, ReadOK i v h f s

theorem stitch (hx : 0 < n) {g : Color ℕ}
    (ha : Stitched x 1 f a b) (hb : Stitched (x+6) n g b c) :
    Stitched x (n+1) (fun k => if k < x+6 then f k else g k) a c := by
  refine ⟨by simp [ha.1],?_,?_⟩
  · dsimp only; rw [ite_eq_right (by omega),show x+6*(n+1)-1=x+6+6*n-1 by omega,hb.2.1]
  intro k hk
  dsimp only
  by_cases hh : k < 2
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    exact ha.2.2 k hh
  by_cases h2 : k = 2
  · subst k
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]
    exact (show f (x+2*2+1) = b by simpa using ha.2.1).trans hb.1.symm
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
      show x+2*k+1=x+6+2*(k-3)+1 by omega,show x+2*k+2=x+6+2*(k-3)+2 by omega]
  exact hb.2.2 _ (by omega)

theorem stitch_signal (v : Color ℕ) {A : List Read} {l : Block.Lit}
    (hn : 0 < n) (hu : ∀ s ∈ A, x+6 ≤ s.1) (he : One i h (x,l) a b)
    (ht : ∃ g, PatchOK i v h g A ∧ Stitched (x+6) n g b c) :
    ∃ f, PatchOK i v h f ((x,l)::A) ∧ Stitched x (n+1) f a c := by
  obtain ⟨f,hf,h₁⟩ := one_fill v he
  obtain ⟨g,hg,h₂⟩ := ht
  refine ⟨_,?_,stitch hn h₁ h₂⟩
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact hf.congr (fun k hk => ite_eq_left (by rw [group,List.mem_range'_1] at hk; exact hk.2))
  · exact (hg s hs).congr (fun k hk => ite_eq_right (by
      rw [group,List.mem_range'_1] at hk; have := hu s hs; omega))

theorem four_fill (v : Color ℕ) {u : Sel}
    (ht : Trail i h (four x u) a b) :
    ∃ f, PatchOK i v h f (four x u) ∧ Stitched (x+1) 4 f a b := by
  unfold four at *
  cases ht with | cons h1 t1 =>
   cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
     cases t3 with | cons h4 he =>
      cases he
      apply stitch_signal v (by decide) _ h1
      · apply stitch_signal v (by decide) _ h2
        · apply stitch_signal v (by decide) _ h3
          · obtain ⟨f,hf,hs⟩ := one_fill v h4
            exact ⟨f,fun _ hh => (List.mem_singleton.mp hh).symm ▸ hf,hs⟩
          · simp
        · simp
      · simp

theorem Trail.flat {A : List Read} (ht : Trail i h A a b)
    (hh : ∀ s ∈ A, s.2.1 ≠ i) : a = b := by
  induction ht with
  | nil => rfl
  | cons he ht ih =>
    rw [One,ite_eq_right (hh _ List.mem_cons_self)] at he
    exact he.trans (ih (fun s hs => hh _ (List.mem_cons_of_mem _ hs)))

def draw (x : ℕ) (a b : Bool) (f : Color ℕ) (k : ℕ) :=
  if k = 0 then a else if k = 25 then b else f (x+k)

theorem idle_fill (v : Color ℕ) {u : Sel} {d : Option Bool}
    (ht : Trail i h (four x u) a b) (hu : used u i → d = none) :
    ∃ f, PatchOK i v h f (four x u) ∧
      Respects (Slots.localState d) (draw x a b f) := by
  by_cases hm : used u i
  · obtain ⟨f,hf,hg⟩ := four_fill v ht
    refine ⟨f,hf,?_⟩
    rw [hu hm,Slots.localState,Fast.start]
    intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    have hk' := List.mem_range.mp hk
    change draw x a b f (2*k) = draw x a b f (2*k+1)
    by_cases h0 : k = 0
    · subst k; simp [draw,hg.1]
    by_cases h12 : k = 12
    · subst k; simpa [draw] using hg.2.1
    simp only [draw,ite_eq_right (by omega : 2*k ≠ 0),ite_eq_right (by omega : 2*k+1 ≠ 0),
      ite_eq_right (by omega : 2*k ≠ 25),ite_eq_right (by omega : 2*k+1 ≠ 25)]
    rw [show x+2*k=x+1+2*(k-1)+1 by omega,show x+(2*k+1)=x+1+2*(k-1)+2 by omega]
    exact hg.2.2 _ (by omega)
  · have hh : ∀ s ∈ four x u, s.2.1 ≠ i := by
      simp only [four,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        implies_true,and_true]
      unfold used at hm
      grind
    obtain rfl := ht.flat hh
    refine ⟨fun _ => a,fun s hs => ?_,?_⟩
    · simp [ReadOK,hh s hs,Respects]
    · simp [Respects,draw]

end SmithOdd.Short.Geometry
