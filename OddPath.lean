module

public import SmithOdd.HubWordExit

@[expose] public section

/-!
An odd path for the root of the simplified SMITH construction.
0 is the marked start. The far end 2m+2 has two wire ports, an extra wire
back to 0 and the external pivot wire. 1,...,2m+1 are exactly the tape.
-/
namespace SmithOdd.OddPath
open Network Tape
set_option maxHeartbeats 1000000

/-- Edge i joins i to i+1. The two virtual outside edges are never omitted. -/
def FitsPath (m j : ℕ) (skip : ℕ → Bool) : Prop :=
  j ≤ 2*m+2 ∧ skip (2*m+2) = false ∧
  ∀ i ≤ 2*m+2, (if i = 0 then 0 else (skip (i-1)).toNat) + (skip i).toNat =
      if i = j then 0 else 1

def omitEdge (j i : ℕ) : Bool :=
  if i < j then decide (i%2 = 0) else decide (i%2 = 1)

private theorem toNat_decide (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by by_cases h : p <;> simp [h]

theorem path_iff (m j : ℕ) (s : ℕ → Bool) :
    FitsPath m j s ↔ j ≤ 2*m+2 ∧ j%2 = 0 ∧
      ∀ i ≤ 2*m+2, s i = omitEdge j i := by
  constructor
  · rintro ⟨hj,_,h⟩
    have pre (i : ℕ) (hi : i < j) : s i = decide (i%2 = 0) := by
      induction i with
      | zero =>
        have t := h 0 (by omega)
        cases e : s 0 <;> simp [e,Nat.ne_of_lt hi] at t ⊢
      | succ i ih =>
        have t := h (i+1) (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih (by omega),
          Nat.ne_of_lt hi] at t
        cases e : s (i+1) <;> simp [e] at t ⊢ <;> omega
    have hjj := h j hj
    have hz : s j = false := by
      cases e : s j <;> simp [e] at hjj ⊢
    have par : j%2 = 0 := by
      by_cases zero : j = 0
      · omega
      simp [zero,pre (j-1) (by omega),hz] at hjj
      omega
    refine ⟨hj,par,?_⟩
    intro i hi
    induction i with
    | zero =>
      by_cases e : 0 < j
      · simp [omitEdge,e,pre _ e]
      · obtain rfl : j = 0 := by omega
        simp [omitEdge,hz]
    | succ i ih =>
      have t := h (i+1) hi
      simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,ih (by omega)] at t
      unfold omitEdge at t ⊢
      cases e : s (i+1) <;> simp only [e,Bool.toNat_true,Bool.toNat_false] at t ⊢ <;> split_ifs at t ⊢ <;> simp at * <;> omega
  · rintro ⟨hj,par,h⟩
    refine ⟨hj,?_,?_⟩
    · simp [h _ le_rfl,omitEdge,show ¬2*m+2 < j by omega]
    intro i hi
    rw [h i hi,h (i-1) (by omega)]
    unfold omitEdge
    split_ifs <;> simp only [toNat_decide] <;> split_ifs <;> omega

variable {V : Type} [DecidableEq V] {p : V} {a : ℕ → V} {M : ℕ → Wires V}
    {E : Wires V} {m k : ℕ}

abbrev Site (V : Type) (m : ℕ) := V ⊕ Fin (2*m+1)
def leg (m : ℕ) (i : ℕ) : Site V m := .inr ⟨i%(2*m+1),Nat.mod_lt _ (by omega)⟩

def wires (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ) (E : Wires V) :
    Wires (Site V m) :=
  weave p a M (fun j => leg m (j-2)) m Sum.inl ++ rename Sum.inl E

def col (m : ℕ) (f : Color V) (g : Color ℕ) : Color (Site V m) :=
  Sum.elim f fun i => g i.val

omit [DecidableEq V] in
theorem col_leg (f : Color V) (g : Color ℕ) (i : ℕ) (hi : i ≤ 2*m) :
    col m f g (leg m i) = g i := by
  simp [col,leg,Nat.mod_eq_of_lt (show i < 2*m+1 by omega)]

theorem wires_iff (c : Color (Site V m)) :
    Respects (wires p a M m E) c ↔
      Fixed p a M m (c ∘ Sum.inl) (c ∘ leg m) ∧ Respects E (c ∘ Sum.inl) := by
  simp only [wires,respects_append,rename_respects,weave_iff]
  have he : body (c ∘ fun j => leg m (j-2)) = c ∘ leg m := by
    funext i
    simp [body]
  rw [he]

def Pass (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m : ℕ) (E : Wires V)
    (r : Color V → Color ℕ → Prop) :=
  ∀ c : Color (Site V m), Respects (wires p a M m E) c →
     r (c ∘ Sum.inl) (c ∘ leg m) → Constant c

theorem atRow (hc : ∀ i < m, Change p (a i) (M i) (M (i+1))) (hk : k ≤ m) :
    Pass p a M m E (Row p m k) ↔ Joined (M k ++ E) := by
  simp only [Pass,wires_iff,Network.Joined,respects_append]
  constructor
  · intro h f hf
    obtain ⟨g,hg⟩ := (realizes (f := f) hc hk).1.mp hf.1
    have hg' := (fits_congr hk (fun i hi => (hc i hi).ne) (col_leg f g)).mpr hg
    exact fun u v => h (col m f g) ⟨hg'.1,hf.2⟩ hg'.2 (.inl u) (.inl v)
  · rintro h c ⟨hfix,he⟩ hr
    have hs := realizes (f := c ∘ Sum.inl) hc hk
    have hf := h _ ⟨hs.1.mpr ⟨_,hfix,hr⟩,he⟩
    have hg := hs.2 _ _ ⟨hfix,hr⟩ (fun v => hf v p)
    have hu (u : Site V m) : c u = c (.inl p) := by
      rcases u with v|⟨i,hi⟩
      · exact hf v p
      · simpa [leg,Nat.mod_eq_of_lt hi] using hg i (by omega)
    exact fun u v => (hu u).trans (hu v).symm

/-- Delete just the bridge for command k. -/
def common (m k : ℕ) : Wires ℕ :=
  ((List.range k).map fun i => (2*i,2*i+1)) ++
  ((List.range' (k+1) (m-k-1)).map fun i => (2*i+1,2*i+2))

def Rest (m k : ℕ) (g : Color ℕ) : Prop :=
  (∀ i < k, g (2*i) = g (2*i+1)) ∧
  ∀ i, k < i → i < m → g (2*i+1) = g (2*i+2)

theorem common_iff (g : Color ℕ) : Respects (common m k) g ↔ Rest m k g := by
  simp [common,Respects,Rest]
  constructor
  · intro h
    exact ⟨fun i hi => h _ _ (.inl ⟨i,hi,rfl,rfl⟩),
      fun i hi hj => h _ _ (.inr ⟨i,⟨hi,by omega⟩,rfl,rfl⟩)⟩
  · rintro ⟨hl,hr⟩ _ _ (⟨i,hi,rfl,rfl⟩|⟨i,⟨hi,hj⟩,rfl,rfl⟩)
    · exact hl _ hi
    · exact hr _ hi (by omega)

/-- The socket list of r consecutive pairs is a consecutive range of length 2r. -/
private theorem even_ends (b r : ℕ) :
    ends ((List.range r).map fun i => (2*i+b,2*i+b+1)) = List.range' b (2*r) := by
  induction r with
  | zero => simp [ends]
  | succ r ih =>
    rw [List.range_succ,List.map_append,show 2*(r+1) = 2*r+1+1 by omega,
      List.range'_1_concat,List.range'_1_concat]
    rw [show ∀ a b : Wires ℕ, ends (a ++ b) = ends a ++ ends b
      from fun _ _ => List.flatMap_append,ih]
    simp [ends, Nat.add_comm b]; omega

theorem split_ends (hk : k < m) :
    (ends (common m k) ++ [2*k,2*k+1,2*k+2]).Perm (List.range (2*m+1)) := by
  have h1 : ends ((List.range k).map fun i => (2*i,2*i+1)) = List.range' 0 (2*k) :=
    even_ends 0 k
  have h2 : ends ((List.range' (k+1) (m-k-1)).map fun i => (2*i+1,2*i+2)) =
      List.range' (2*k+3) (2*(m-k-1)) := by
    rw [← even_ends, List.range'_eq_map_range,List.map_map]
    congr 2
    funext i
    simp [Prod.ext_iff]
    omega
  rw [common,show ∀ a b : Wires ℕ, ends (a ++ b) = ends a ++ ends b
    from fun _ _ => List.flatMap_append,h1,h2,List.append_assoc]
  apply (List.Perm.append_left _ List.perm_append_comm).trans
  rw [List.range_eq_range',show 2*m+1 = 2*k + (3+2*(m-k-1)) by omega,
    ← List.range'_append_1]
  rw [Nat.add_comm 3, List.range'_succ (n := 2*(m-k-1)+2), List.range'_succ (n := 2*(m-k-1)+1), List.range'_succ (n := 2*(m-k-1))]
  simp
variable [Fintype V]

omit [DecidableEq V] in
private theorem all_legs (m : ℕ) :
    ((allSites V).map Sum.inl ++ (List.range (2*m+1)).map (leg m)).Perm
      (allSites (Site V m)) := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · rintro (v|⟨i,hi⟩)
    · simp [allSites]
    · apply iff_of_true _ (by simp)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi, by
        simp [leg,Nat.mod_eq_of_lt hi]⟩)
  · apply List.nodup_append.mpr
    refine ⟨List.Nodup.map Sum.inl_injective (Finset.nodup_toList _),
      List.Nodup.map_on ?_ List.nodup_range,?_⟩
    · intro i hi j hj h
      simpa [leg,Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt
        (List.mem_range.mp hj)] using h
    · intro u hu v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      simp [leg]

def rest (p : V) (a : ℕ → V) (M : ℕ → Wires V) (m k : ℕ) (E : Wires V) :
    Wires (Site V m) :=
  wires p a M m E ++ rename (leg m) (common m k)

private theorem ends_app {U : Type} (A B : Wires U) :
    ends (A ++ B) = ends A ++ ends B := List.flatMap_append

theorem four (hc : ∀ i < m, Change p (a i) (M i) (M (i+1)))
    (hp : Perfect (M 0)) (he : Perfect E) (hk : k < m) :
    OpenFour (rest p a M m k E) (.inl p)
      (leg m (2*k)) (leg m (2*k+2)) (leg m (2*k+1)) := by
  let l : ℕ → Site V m := fun j => leg m (j-2)
  have ha : ∀ i < m, a i ∈ allSites V ∧ p ≠ a i :=
    fun i hi => ⟨by simp [allSites],(hc i hi).ne⟩
  have hw := weave_ends l (Finset.nodup_toList _) (by simp) ha hp Sum.inl
  have ht : (List.range' 2 (2*m+1)).map l = (List.range (2*m+1)).map (leg m) := by
    rw [List.range'_eq_map_range,List.map_map]
    simp [l,Function.comp_def]
  rw [ht] at hw
  have h1 := hw.trans (all_legs m)
  have h2 : (ends (rename (Sum.inl : V → Site V m) E) ++ ends (rename (leg m) (common m k)) ++
      [leg m (2*k),leg m (2*k+2),leg m (2*k+1)]).Perm (allSites (Site V m)) := by
    rw [rename_ends,rename_ends,List.append_assoc]
    apply List.Perm.trans _ (all_legs m)
    apply List.Perm.append (he.map _)
    have hx := (split_ends hk).map (leg (V := V) m)
    rw [List.map_append] at hx
    exact (List.Perm.append_left _ (.cons _ (List.Perm.swap _ _ _))).trans hx
  unfold OpenFour rest wires
  simp only [ends_app,List.append_assoc]
  rw [List.append_assoc] at h2
  apply List.Perm.trans _ (h1.append h2)
  rw [List.cons_append]
  simp only [← List.append_assoc]
  exact List.perm_middle

omit [Fintype V] [DecidableEq V] in
private theorem before (hk : k < m) (f : Color V) (g : Color ℕ) :
    Row p m k f g ↔ f p = g (2*k) ∧ g (2*k+2) = g (2*k+1) ∧ Rest m k g := by
  unfold Row Rest
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he.symm,?_,?_,?_⟩
    · exact (show g (2*k+1) = g (2*k+2) from by simpa using h k hk).symm
    · intro i hi
      simpa [hi] using h i (by omega)
    · intro i hi hj
      simpa [show ¬i < k by omega] using h i hj
  · rintro ⟨he,hx,hl,hr⟩
    refine ⟨he.symm,fun i hi => ?_⟩
    split
    · exact hl _ (by omega)
    · by_cases e : i = k
      · exact e.symm ▸ hx.symm
      · exact hr _ (by omega) hi

omit [Fintype V] [DecidableEq V] in
private theorem after (hk : k < m) (f : Color V) (g : Color ℕ) :
    Row p m (k+1) f g ↔ f p = g (2*k+2) ∧ g (2*k) = g (2*k+1) ∧ Rest m k g := by
  unfold Row Rest
  rw [Nat.mul_succ]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he.symm,?_,?_,?_⟩
    · simpa using h k hk
    · intro i hi
      simpa [show i < k+1 by omega] using h i (by omega)
    · intro i hi hj
      simpa [show ¬i < k+1 by omega] using h i hj
  · rintro ⟨he,hx,hl,hr⟩
    refine ⟨he.symm,fun i hi => ?_⟩
    split
    · by_cases e : i = k
      · exact e.symm ▸ hx
      · exact hl _ (by omega)
    · exact hr _ (by omega) hi

omit [Fintype V] in
private theorem complete {x y z : ℕ} {R : Color V → Color ℕ → Prop}
    (eq : ∀ f g, R f g ↔ f p = g x ∧ g y = g z ∧ Rest m k g) :
    Pass p a M m E R ↔
    Joined ((Sum.inl p,leg m x)::(leg m y,leg m z)::rest p a M m k E) := by
  simp only [Pass,Network.Joined,rest,respects_cons,respects_append,rename_respects,
    common_iff,eq,Function.comp_apply]
  exact forall_congr' fun _ => by tauto

/-- The lost leg goes to P and the two retained path edges bypass the lost socket. -/
def Hole (p : V) (m k : ℕ) (f : Color V) (g : Color ℕ) :=
  f p = g (2*k+1) ∧ g (2*k) = g (2*k+2) ∧ Rest m k g

theorem exit_iff (hc : ∀ i < m, Change p (a i) (M i) (M (i+1)))
    (hp : Perfect (M 0)) (he : Perfect E) (hk : k < m) :
    Pass p a M m E (Hole p m k) ↔
      ¬(Joined (M k ++ E) ↔ Joined (M (k+1) ++ E)) := by
  rw [← atRow hc (Nat.le_of_lt hk),← atRow hc (Nat.succ_le_of_lt hk),
      complete (before hk),complete (after hk),complete (R := Hole p m k)
        (x := 2*k+1) (y := 2*k) (z := 2*k+2) (k := k) (fun _ _ => Iff.rfl)]
  exact global_xor (four hc hp he hk)

end SmithOdd.OddPath
