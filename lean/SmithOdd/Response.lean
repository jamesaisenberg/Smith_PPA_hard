module
public import SmithOdd.Memory

/-! Express the simultaneous test on the original root labels. On a
passive cell the storage word supplies one and the same bit at all reads.
At an active child the only new matching is on eight terminals. -/
@[expose] public section
namespace SmithOdd.Hub.Memory
open Network Tape Pairing
variable (M : Memory) {j i : ℕ} {d : Move} {b : ℕ → Bool} {r : ℕ}
  {g : Color ℕ} {q : Bool}

def supplies (j : ℕ) (b : Bool) := (M.occ j).flatMap fun x => signal x (!b)
def external (b : ℕ → Bool) := M.fixed ++ M.children.flatMap fun j => M.supplies j (b j)

def colors (j : ℕ) (g : Color ℕ) (q : Bool) (x : ℕ) : Bool :=
  if x = 0 then g 0 else if x = 1 then q else g (M.input j x)

def eight (x : ℕ) (g : Color ℕ) (q : Bool) (u : ℕ) : Bool :=
  if u = 0 then g 0 else if u = 1 then q else g (x+(u-2))

theorem local_colors (j i : ℕ) (g : Color ℕ) (q : Bool) {u : ℕ} (hu : u < 8) :
    (M.colors j g q ∘ Store.shift i) u = eight (M.atIndex j i) g q u := by
  by_cases h : u < 2
  · simp [colors,eight,Store.shift,h]; split_ifs <;> first | rfl | omega
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have h0 : Store.shift i (2+x) ≠ 0 := by unfold Store.shift; split <;> omega
    have h1 : Store.shift i (2+x) ≠ 1 := by unfold Store.shift; split <;> omega
    simp only [colors,eight,Function.comp_apply,h0,h1,show 2+x ≠ 0 by omega,
      show 2+x ≠ 1 by omega,ite_false,M.input_shift j i x (by omega)]
    simp

theorem one_color (j i : ℕ) (v : Bool) :
    Respects (Store.piece i v) (M.colors j g q) ↔ Respects (signal (M.atIndex j i) v) g := by
  rw [Store.piece,rename_respects]
  have he : Respects (signal 2 v) (M.colors j g q ∘ Store.shift i) ↔
      Respects (signal 2 v) (eight (M.atIndex j i) g q) := by
    apply respects_congr
    intro x hx
    exact M.local_colors _ _ _ _ ((Store.cell_matches v).mem.mp
      (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 1 hx)))
  rw [he]
  cases v <;> simp [signal,eight,Respects]

def suppliedAt (j : ℕ) (L : List ℕ) (v : Bool) :=
  L.flatMap fun i => signal (M.atIndex j i) v

theorem all_colors (j : ℕ) (L : List ℕ) (v : Bool) :
    Respects (Store.entries L v) (M.colors j g q) ↔
      Respects (M.suppliedAt j L v) g := by
  induction L with
  | nil => simp [Store.entries,suppliedAt,Respects]
  | cons i L ih =>
    simp only [Store.entries,suppliedAt,List.flatMap_cons,respects_append,M.one_color] at ih ⊢
    rw [ih]

theorem passive (hj : j ∈ M.children) (hn : j ≠ d.ring) :
    Respects ((M.scheme.word j).row (M.scheme.row d b r j)) (M.scheme.child d g q j) ↔
    Respects (M.supplies j (b j)) g := by
  have hc : M.scheme.child d g q j = M.colors j g (g 0) := by
    funext u; simp [Scheme.child,colors,hn,scheme]
  have hw : M.scheme.word j = Store.word (M.present j hj) (M.dir j) := M.child_word hj
  rw [Scheme.row,ite_eq_right hn,hw,hc,Store.endpoint,M.all_colors]
  exact (and_iff_right (show M.colors j g (g 0) 0 = M.colors j g (g 0) 1 from rfl)).trans
    (by rw [show M.suppliedAt j (List.range (M.occ j).length) (!b j) = M.supplies j (b j) from by_index (M.occ j) (fun x => signal x (!b j))])

theorem flat_colors {α : Type} {L : List α} {p : α → Pairing.Wiring} :
    Respects (L.flatMap p) g ↔ ∀ j ∈ L, Respects (p j) g := by
  induction L with
  | nil => simp [Respects]
  | cons i L ih => simp [ih]

theorem external_iff : Respects (M.external b) g ↔
    Respects M.fixed g ∧ ∀ j ∈ M.children, Respects (M.supplies j (b j)) g := by
  rw [external,respects_append,flat_colors]

theorem root_iff (hd : d.ring = 0) :
    M.scheme.Pass d b r ↔ Passes M.root.n (M.root.row r) (M.external b) := by
  have he (j : ℕ) (hj : j ∈ M.children) : j ≠ d.ring :=
    hd.symm ▸ M.scheme.child_ne hj
  have h0 : M.scheme.word 0 = M.root := M.root_word
  constructor
  · intro h g ht hw
    obtain ⟨ha,hb⟩ := M.external_iff.mp hw
    have hs : M.scheme.Witness d b r g false :=
      ⟨ha,by simp only [Scheme.top,hd,ite_true,h0]; exact ht,
       fun j hj => (M.passive hj (he _ hj)).mpr (hb _ hj)⟩
    rw [← h0]
    exact (h g false hs).1
  · intro h g q t
    have ht := t.root
    simp only [Scheme.top,hd,ite_true,h0] at ht
    refine ⟨?_,fun hn => False.elim (hn hd)⟩
    rw [h0]
    exact h g ht (M.external_iff.mpr
      ⟨t.fixed,fun j hj => (M.passive hj (he _ hj)).mp (t.store j hj)⟩)


def Cross (j : ℕ) (g : Color ℕ) (q : Bool) :=
  let k := (j-3)/2
  Respects (M.root.inner k) (crossed 0 (target M.root.cmds k) g q)

def readList (L : List ℕ) (v : Bool) := L.flatMap fun x => signal x v

structure OpenRead (j : ℕ) (b : ℕ → Bool) (A B : List ℕ) (g : Color ℕ) (q : Bool) : Prop where
  fixed : Respects M.fixed g
  cross : M.Cross j g q
  others : ∀ i ∈ M.children, i ≠ j → Respects (M.supplies i (b i)) g
  before : Respects (readList A true) g
  after : Respects (readList B false) g

def Uniform (g : Color ℕ) (q : Bool) := (∀ u < M.root.n, g u = g 0) ∧ q = g 0

def Filled (x : ℕ) (g : Color ℕ) (q : Bool) := ∀ u < 8, eight x g q u = g 0

/-- It suffices to prove the exterior pairs in cases where making the
eight contacts equal leaves no independent color. A detached circuit
away from the eight terminals makes the premise false. -/
def Oriented (j : ℕ) (b : ℕ → Bool) :=
  ∀ A x B, M.occ j = A ++ x :: B →
    (∀ g q, M.OpenRead j b A B g q → Filled x g q → M.Uniform g q) →
    ∀ g q, M.OpenRead j b A B g q → Respects (Store.outside (M.mode j x)) (eight x g q)

def activeAt (j : ℕ) (b : ℕ → Bool) (A : List ℕ) (x : ℕ) (B : List ℕ) (k : ℕ) :=
  ∀ g q, M.OpenRead j b A B g q →
    Respects (stateAt initial8 (Store.code (M.mode j x)) k) (eight x g q) → M.Uniform g q

theorem active_iff (h : M.Oriented j b) {A B : List ℕ} {x : ℕ}
    (he : M.occ j = A ++ x :: B) (k : ℕ) :
    M.activeAt j b A x B k ↔
    ∀ g q, M.OpenRead j b A B g q → Filled x g q → M.Uniform g q := by
  constructor
  · intro ht g q hw hf
    apply ht g q hw
    have hm := (run_matches (show Matches 8 initial8 from Store.cell_matches false)
      (legal_take (Store.legal (M.mode j x)) k))
    intro e hem
    obtain ⟨ha,hb⟩ := endpoints (Or.inl (show (e.1,e.2) ∈ _ from hem))
    exact (hf _ (hm.mem.mp ha)).trans (hf _ (hm.mem.mp hb)).symm
  · intro ht g q hw hr
    exact ht g q hw (Store.pass _ k _ hr (h A x B he ht g q hw))

theorem split_occ {P S : List ℕ} (hr : P ++ i :: S = List.range (M.occ j).length) :
    M.occ j = (P.map (M.atIndex j)) ++ (M.atIndex j i) :: S.map (M.atIndex j) := by
  have he : (List.range (M.occ j).length).map (M.atIndex j) = M.occ j := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp [atIndex,List.getD_eq_getElem?_getD,h2]
  rw [← hr,List.map_append,List.map_cons] at he
  exact he.symm


theorem read_iff (hj : d.ring ∈ M.children) {P S : List ℕ}
    (hr : P ++ i :: S = List.range (M.occ d.ring).length)
    (k : ℕ) (hk : k ≤ (Store.moves (M.dir d.ring) i).length) :
    M.scheme.Pass d b ((Store.commands (M.dir d.ring) P).length+k) ↔
    M.activeAt d.ring b (P.map (M.atIndex d.ring)) (M.atIndex d.ring i)
      (S.map (M.atIndex d.ring)) k := by
  let r := (Store.commands (M.dir d.ring) P).length+k
  have hn := M.scheme.child_ne hj
  have h0 : M.scheme.word 0 = M.root := M.root_word
  have he (g : Color ℕ) (q : Bool) :
      Respects ((M.scheme.word d.ring).row (M.scheme.row d b r d.ring))
        (M.scheme.child d g q d.ring) ↔
      (Respects (readList (P.map (M.atIndex d.ring)) true) g ∧
       Respects (readList (S.map (M.atIndex d.ring)) false) g) ∧
      Respects (stateAt initial8 (Store.code (M.dir d.ring i)) k)
        (eight (M.atIndex d.ring i) g q) := by
    have hc : M.scheme.child d g q d.ring = M.colors d.ring g q := by
      funext u; simp only [Scheme.child,colors,scheme,ite_true]
    have hw : M.scheme.word d.ring = Store.word (M.present d.ring hj) (M.dir d.ring) :=
      M.child_word hj
    rw [Scheme.row,ite_eq_left rfl,hw,hc,Store.word,Closing.row]
    unfold r
    rw [Store.at_read hr _ _ hk,Store.others,respects_append,M.all_colors,M.all_colors]
    simp only [readList,List.flatMap_map,suppliedAt]
    apply and_congr Iff.rfl
    apply respects_congr
    intro u hu
    exact M.local_colors _ _ _ _ ((run_matches (show Matches 8 initial8 from Store.cell_matches false)
      (legal_take (Store.legal (M.dir d.ring i)) k)).mem.mp hu)
  have ht (g : Color ℕ) (q : Bool) : M.scheme.top d r g q ↔ M.Cross d.ring g q := by
    simp only [Scheme.top,ite_eq_right hn,h0,Cross]
  have hu (g : Color ℕ) (q : Bool) : M.scheme.Uniform d g q ↔ M.Uniform g q := by
    rw [Scheme.Uniform,h0,Uniform]; exact and_congr Iff.rfl (imp_iff_right hn)
  constructor
  · intro h g q hw ha
    apply (hu g q).mp
    refine h g q ⟨hw.fixed,(ht g q).mpr hw.cross,?_⟩
    intro a hmem
    by_cases hne : a = d.ring
    · subst a; exact (he g q).mpr ⟨⟨hw.before,hw.after⟩,ha⟩
    · exact (M.passive hmem hne).mpr (hw.others _ hmem hne)
  · intro h g q hw
    obtain ⟨⟨ha,hb⟩,hc⟩ := (he g q).mp (hw.store _ hj)
    exact (hu g q).mpr (h g q ⟨hw.fixed,(ht g q).mp hw.root,fun a hm hne =>
      (M.passive hm hne).mp (hw.store a hm),ha,hb⟩ hc)


theorem locate_step (m : ℕ → Store.Mode) (L : List ℕ) (r : ℕ)
    (hr : r < (Store.commands m L).length) :
    ∃ P i S k, P ++ i :: S = L ∧ r = (Store.commands m P).length+k ∧
      k < (Store.moves m i).length := by
  induction L generalizing r with
  | nil => simp [Store.commands] at hr
  | cons i L ih =>
    rw [show Store.commands m (i::L) = Store.moves m i ++ Store.commands m L from rfl,
      List.length_append] at hr
    by_cases hk : r < (Store.moves m i).length
    · exact ⟨[],i,L,r,rfl,(Nat.zero_add _).symm,hk⟩
    obtain ⟨P,j,S,k,hp,he,hl⟩ := ih (r-(Store.moves m i).length) (by omega)
    refine ⟨i::P,j,S,k,by simp [hp],?_,hl⟩
    rw [show Store.commands m (i::P) = Store.moves m i ++ Store.commands m P from rfl,
      List.length_append]
    omega

theorem flat (hj : d.ring ∈ M.children) (h : M.Oriented d.ring b) (r : ℕ) :
    M.scheme.Pass d b r ↔ M.scheme.Pass d b (r+1) := by
  let n := (M.occ d.ring).length
  let m := M.dir d.ring
  by_cases hh : r < (Store.program n m).length
  · obtain ⟨P,i,S,k,hr,he,hk⟩ := locate_step m (List.range n) r hh
    have he' := M.split_occ (j := d.ring) hr
    rw [he,Nat.add_assoc,M.read_iff hj hr k hk.le,M.read_iff hj hr (k+1) hk,
      M.active_iff h he',M.active_iff h he']
  · have he : (M.scheme.word d.ring).row r = (M.scheme.word d.ring).row (r+1) := by
      have hw : M.scheme.word d.ring = Store.word (M.present d.ring hj) m := M.child_word hj
      rw [hw,Store.word,Closing.row,Closing.row,stateAt,stateAt,
        List.take_of_length_le (le_of_not_gt hh),
        List.take_of_length_le ((le_of_not_gt hh).trans (Nat.le_succ _))]
    have hw (g : Color ℕ) (q : Bool) : M.scheme.Witness d b r g q ↔ M.scheme.Witness d b (r+1) g q := by
      have ht : M.scheme.top d r g q ↔ M.scheme.top d (r+1) g q := by
        simp only [Scheme.top,ite_eq_right (M.scheme.child_ne hj)]
      have hc (i : ℕ) : (M.scheme.word i).row (M.scheme.row d b r i) =
          (M.scheme.word i).row (M.scheme.row d b (r+1) i) := by
        unfold Scheme.row; split; next h => subst i; exact he
        rfl
      exact ⟨fun t => ⟨t.fixed,ht.mp t.root,fun i hi => by rw [← hc]; exact t.store i hi⟩,
        fun t => ⟨t.fixed,ht.mpr t.root,fun i hi => by rw [hc]; exact t.store i hi⟩⟩
    simp only [Scheme.Pass,hw]

theorem no_child (hd : d.Valid M.scheme.shape.board) (hj : d.ring ∈ M.children)
    (h : M.Oriented d.ring b) : ¬ M.scheme.build.Accept d b := by
  have hn := M.scheme.child_ne hj
  have hk := hd.2.resolve_left (fun h => hn (hd.1.2.2.1 h))
  rw [M.scheme.exit hd (show d.slot = 2*(d.slot/2)+1 by omega)]
  exact not_not_intro (M.flat hj h _)

end SmithOdd.Hub.Memory
