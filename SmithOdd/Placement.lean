module
public import SmithOdd.Scheme

/-! Every generated contact has exactly one use. -/
@[expose] public section
namespace SmithOdd.Hub.Scheme
open Network Pairing Tape

variable (D : Scheme)

private theorem consM (x : ℕ) (l : List ℕ) :
    ((x :: l : List ℕ) : Multiset ℕ) = {x} + (l : Multiset ℕ) := rfl

private theorem separateM (l : List ℕ) (a b : ℕ → List ℕ) :
    ((l.flatMap fun i => a i ++ b i : List ℕ) : Multiset ℕ) =
    (l.flatMap a : Multiset ℕ) + (l.flatMap b : Multiset ℕ) := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons i l ih =>
    simp only [List.flatMap_cons,← Multiset.coe_add,ih]
    ac_rfl

private theorem pairM (l : List ℕ) (a b : ℕ → ℕ) :
    (ends (l.map fun i => (a i,b i)) : Multiset ℕ) =
      (l.map a : Multiset ℕ) + (l.map b : Multiset ℕ) := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons i l ih =>
    rw [List.map_cons,show ∀ x y W, ends ((x,y)::W) = x :: y :: ends W
      from fun _ _ _ => rfl]
    simp only [List.map_cons,consM,ih]
    ac_rfl

def ringSlots := (0 :: D.children).flatMap fun i =>
  (positive (D.word i).size).map (D.loc i)

theorem slot_nd : D.ringSlots.Nodup := by
  have hr : (0 :: D.children).Nodup :=
    List.nodup_cons.mpr ⟨fun hj => D.child_ne hj rfl,D.distinct⟩
  have inj (i : ℕ) (hi : i ∈ D.shape.board.rings) (k : ℕ)
      (hk : k ∈ positive (D.word i).size) (j : ℕ) (hj : j ∈ D.shape.board.rings)
      (l : ℕ) (hl : l ∈ positive (D.word j).size) (he : D.loc i k = D.loc j l) :
      i = j ∧ k = l := by
    have ha := D.shape.board.pos_eq hi (positive_mem.mp hk).2 hj (positive_mem.mp hl).2
    unfold loc proxy at he
    split_ifs at he
    · omega
    · unfold Board.pos at he; omega
    · unfold Board.pos at he; omega
    · exact ha.mp he
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun i hi => List.Nodup.map_on
      (fun k hk l hl h => (inj i hi k hk i hi l hl h).2) List.nodup_range.tail
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hr)
    intro i j hi hj hn x hx hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hy
    exact hn (inj _ hi _ hk _ hj _ hl he.symm).1

theorem slots_perm : (0 :: D.ringSlots).Perm (D.shape.board.free ++ D.children.map proxy) := by
  have odd (j : ℕ) : proxy j % 2 = 1 := by unfold proxy; omega
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro x
    rw [List.mem_cons,List.mem_append,List.mem_map]
    constructor
    · rintro (rfl|hx)
      · exact .inl D.shape.board.zero_free
      obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hp,hl⟩ := positive_mem.mp hk
      unfold loc
      split
      next h => exact .inr ⟨_,h.2,rfl⟩
      next h => exact .inl ((D.shape.board.pos_free hi hl).mpr ⟨hp.ne',h⟩)
    · rintro (hx|⟨j,hj,rfl⟩)
      · rcases (D.shape.board.mem_core _).mp (D.shape.board.free_core hx) with
          rfl|⟨i,hi,k,hk,rfl⟩
        · exact .inl rfl
        obtain ⟨hk0,hb⟩ := (D.shape.board.pos_free hi hk).mp hx
        exact .inr (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr
          ⟨k,positive_mem.mpr ⟨Nat.pos_of_ne_zero hk0,hk⟩,ite_eq_right hb⟩⟩)
      · exact .inr (List.mem_flatMap.mpr ⟨0,List.mem_cons_self,List.mem_map.mpr
          ⟨j,positive_mem.mpr ⟨Nat.pos_of_ne_zero (D.child_ne hj),D.shape.bound j hj⟩,
            D.root_loc hj⟩⟩)
  · refine List.nodup_cons.mpr ⟨?_,D.slot_nd⟩
    intro hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
    unfold loc at he
    split at he
    · have := odd k; omega
    · exact D.shape.board.pos_ne _ _ he
  · refine List.nodup_append.mpr ⟨D.shape.free_nd,
      List.Nodup.map (fun i j e => (no_collision i j).mp (.inl e)) D.distinct,?_⟩
    intro x hx y hy e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have he := D.shape.board.even_label (D.shape.board.free_core hx)
    have := odd j
    omega

def terminalsAt (i : ℕ) := (positive (D.word i).n).map (D.name i)
def inputsAt (i : ℕ) := (reads (D.word i)).map (D.input i)

theorem root_eq : D.terminalsAt 0 = (positive (D.word 0).n).map out := by
  apply List.map_congr_left
  intro k hk
  simp [name,(positive_mem.mp hk).1.ne']

theorem child_eq {i : ℕ} (hi : i ∈ D.children) :
    D.terminalsAt i = dummy i :: (D.inputsAt i).map data := by
  unfold terminalsAt inputsAt
  rw [reads_eq (D.width _ hi),List.map_cons,D.name_child hi,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  have h := ((reads_mem (D.width _ hi)).mp hk).1
  simp [name,D.child_ne hi, show k ≠ 0 by omega,h.ne']

theorem childM (l : List ℕ) (h : ∀ i ∈ l, i ∈ D.children) :
    (l.flatMap D.terminalsAt : Multiset ℕ) =
      (l.map dummy : Multiset ℕ) + ((l.flatMap D.inputsAt).map data : Multiset ℕ) := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons i l ih =>
    simp only [List.flatMap_cons,D.child_eq (h i List.mem_cons_self),
      List.map_cons,List.map_append,← Multiset.coe_add,consM,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    ac_rfl

theorem dataM :
    (ends D.build.fixed : Multiset ℕ) + ((D.children.flatMap D.inputsAt).map data : Multiset ℕ) =
      {0} + ((positive (D.word 0).n).map data : Multiset ℕ) := by
  have hp := D.distribute.map data
  rw [List.map_append,pos_range (D.word 0).pos,List.map_cons] at hp
  change (ends (rename data D.fixed) : Multiset ℕ) + _ = _
  rw [rename_ends,Multiset.coe_add]
  exact Multiset.coe_eq_coe.mpr hp

theorem cover : D.build.contacts.Perm (ends D.build.bridges ++ D.shape.board.free) := by
  have hp := Multiset.coe_eq_coe.mpr D.slots_perm
  rw [consM,← Multiset.coe_add] at hp
  rw [← Multiset.coe_eq_coe]
  change ((ends D.build.fixed ++ ((0 :: D.children).flatMap (fun i =>
    D.terminalsAt i ++ (positive (D.word i).size).map (D.loc i))) : List ℕ) : Multiset ℕ) =
    ((ends (D.ordinary ++ D.special) ++ D.shape.board.free : List ℕ) : Multiset ℕ)
  rw [← Multiset.coe_add,separateM, List.flatMap_cons, D.root_eq, ← Multiset.coe_add,
    D.childM _ (fun _ h => h),ends_append,← Multiset.coe_add,← Multiset.coe_add]
  unfold ordinary special
  rw [pairM,pairM]
  rw [← ringSlots]
  calc
    _ = ((positive (D.word 0).n).map out : Multiset ℕ) + (D.children.map dummy : Multiset ℕ) +
      ((ends D.build.fixed : Multiset ℕ) + ((D.children.flatMap D.inputsAt).map data : Multiset ℕ)) +
      (D.ringSlots : Multiset ℕ) := by ac_rfl
    _ = ((positive (D.word 0).n).map out : Multiset ℕ) + (D.children.map dummy : Multiset ℕ) +
      ((positive (D.word 0).n).map data : Multiset ℕ) + ({0} + (D.ringSlots : Multiset ℕ)) := by
        rw [D.dataM]; ac_rfl
    _ = _ := by rw [hp]; ac_rfl


theorem isolated : D.build.Isolated where
  cover := D.cover
  nodup := D.bridges_nd
  fresh i hi hc := by
    have := D.bridge_odd i hi
    have := D.shape.board.even_label hc
    omega
  terminals _ hi _ hu hn := D.terminals hi hu hn
  fixed _ h := D.fixed_base h
  proxy j hj := (D.base_mem _).mpr (.inr (.inr ⟨j,hj,.inl (D.root_loc hj)⟩))
  direct _ _ _ _ h := ite_eq_right h
  hidden := D.hidden
  dummy f he j hj := by
    change f (D.loc 0 j) = f (D.name j 1)
    rw [D.root_loc hj,D.name_child hj]
    exact he (proxy j,dummy j) (List.mem_append_right _ (List.mem_map_of_mem hj))
  idle := D.idle
  hasDummy := D.width
  nz j hj := by
    change 0 ≠ D.loc 0 j ∧ 0 ≠ D.name j 1
    rw [D.root_loc hj,D.name_child hj]; unfold proxy dummy; omega
  unique i hi j hj := by
    simp only [build,D.root_loc hi,D.root_loc hj,D.name_child hi,D.name_child hj]
    exact (no_collision i j).mp
  spare i _ u _ hn ha j hj := by
    simp only [build,D.root_loc hj,D.name_child hj]
    simp only [name,hn,↓reduceIte]
    unfold out data proxy dummy
    split_ifs <;> omega
  separate e he j hj := by
    simp only [build,D.root_loc hj,D.name_child hj]
    exact D.separates he j

end SmithOdd.Hub.Scheme
