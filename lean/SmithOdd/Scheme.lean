module
public import SmithOdd.Compose
public import SmithOdd.HubAssemblyPoly

/-! Input to the compiler consists of a word at the root, one storage
word per hidden command, and the distribution of root contacts among
constants and storage words. Physical labels are assigned here. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Pairing Tape

def positive (n : ℕ) := (List.range n).tail
def reads (w : Word) := (positive w.n).tail

theorem pos_range {n : ℕ} (hn : 0 < n) : List.range n = 0 :: positive n := by
  unfold positive
  rw [List.range_eq_range',show n = (n-1)+1 by omega,List.range'_succ]
  rfl

theorem positive_mem {n i : ℕ} : i ∈ positive n ↔ 0 < i ∧ i < n := by
  cases n with
  | zero => simp [positive]
  | succ n =>
    simp [positive,List.range_eq_range',List.range'_succ,List.mem_range']
    exact ⟨by rintro ⟨_,_,_⟩; omega,fun _ => ⟨i-1,by omega,by omega⟩⟩

theorem reads_eq {w : Word} (h : 1 < w.n) : positive w.n = 1 :: reads w := by
  have hs : w.n = (w.n-2)+1+1 := by omega
  unfold reads positive
  rw [hs,List.range_eq_range',List.range'_succ,List.range'_succ]
  rfl

theorem reads_mem {w : Word} {i : ℕ} (h : 1 < w.n) :
    i ∈ reads w ↔ 1 < i ∧ i < w.n := by
  unfold reads positive
  rw [show w.n = (w.n-2)+1+1 by omega,List.range_eq_range',List.range'_succ,List.range'_succ]
  simp [List.mem_range']
  exact ⟨by rintro ⟨_,_,_⟩; omega,fun _ => ⟨i-2,by omega,by omega⟩⟩

structure Scheme where
  word : ℕ → Word
  children : List ℕ
  fixed : Pairing.Wiring
  input : ℕ → ℕ → ℕ
  distinct : children.Nodup
  hidden : ∀ j ∈ children, ∃ k < (word 0).cmds.length, j = 2*k+3
  width : ∀ j ∈ children, 1 < (word j).n
  idle : ∀ j ∈ children, ∀ b f, Respects ((word j).row ((word j).endIndex b)) f → f 0 = f 1
  distribute : (ends fixed ++ children.flatMap
    (fun j => (reads (word j)).map (input j))).Perm (List.range (word 0).n)

namespace Scheme
variable (D : Scheme)

def shape : Shape where
  children := D.children
  size i := (D.word i).size
  odd j hj := by obtain ⟨_,_,he⟩ := D.hidden j hj; omega
  bound j hj := by
    obtain ⟨_,hk,he⟩ := D.hidden j hj
    unfold Word.size ringSize; omega
  long i _ := (D.word i).long
  even i _ := (D.word i).even
  nodup := D.distinct

def out (k : ℕ) := 8*k+1
def data (k : ℕ) := if k = 0 then 0 else 8*k+3
def proxy (j : ℕ) := 8*j+5
def dummy (j : ℕ) := 8*j+7

def loc (i k : ℕ) :=
  if i = 0 ∧ k ∈ D.children then proxy k else D.shape.board.pos i k

def name (i k : ℕ) :=
  if k = 0 then D.shape.board.parent i else if i = 0 then out k
    else if k = 1 then dummy i else data (D.input i k)

def ordinary := (positive (D.word 0).n).map (fun u => (out u,data u))
def special := D.children.map fun j => (proxy j,dummy j)

theorem child_ne {j : ℕ} (hj : j ∈ D.children) : j ≠ 0 := D.shape.board.child_ne hj

def build : Collection where
  S := D.shape
  word := D.word
  loc := D.loc
  name := D.name
  fixed := rename data D.fixed
  bridges := D.ordinary ++ D.special
  lengths _ _ := rfl
  entry i _ := by simp [loc,show 0 ∉ D.children by exact fun h => D.child_ne h rfl]
  pivot i _ := by simp [name]

theorem mem_ordinary (x : ℕ) : x ∈ ends D.ordinary ↔
    ∃ u, (0 < u ∧ u < (D.word 0).n) ∧ (x = out u ∨ x = data u) := by
  simp [ordinary,ends,List.flatMap_map,positive_mem]

theorem mem_special (x : ℕ) : x ∈ ends D.special ↔
    ∃ j ∈ D.children, x = proxy j ∨ x = dummy j := by
  simp [special,ends,List.flatMap_map]

theorem base_mem (x : ℕ) : x ∈ D.build.base ↔ x = 0 ∨
    (∃ u, (0 < u ∧ u < (D.word 0).n) ∧ (x = out u ∨ x = data u)) ∨
    ∃ j ∈ D.children, x = proxy j ∨ x = dummy j := by
  simp only [Collection.base,build,List.mem_cons,ends_append,List.mem_append,
    mem_ordinary,mem_special]

theorem input_lt {j u : ℕ} (hj : j ∈ D.children) (hu : u ∈ reads (D.word j)) :
    D.input j u < (D.word 0).n := List.mem_range.mp (D.distribute.mem_iff.mp
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,hj,List.mem_map_of_mem hu⟩)))

theorem data_base {k : ℕ} (hk : k < (D.word 0).n) : data k ∈ D.build.base := by
  rw [base_mem]
  by_cases h : k = 0
  · exact .inl (by simp [data,h])
  · exact .inr (.inl ⟨k,⟨by omega,hk⟩,.inr rfl⟩)

private theorem unique_ends {L : List ℕ} {a b : ℕ → ℕ} (h : L.Nodup)
    (hd : ∀ i ∈ L, a i ≠ b i)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
      a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j) :
    (ends (L.map fun i => (a i,b i))).Nodup := by
  simp only [ends,List.flatMap_map]
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun i hi => by simp [hd i hi]
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp h)
    intro i j hi hj hn x hx hy
    have := hs i hi j hj hn
    simp only [List.mem_cons,List.not_mem_nil] at hx hy
    grind

theorem bridges_nd : (ends D.build.bridges).Nodup := by
  change (ends (D.ordinary ++ D.special)).Nodup
  rw [ends_append]
  apply List.nodup_append.mpr
  refine ⟨unique_ends List.nodup_range.tail ?_ ?_, unique_ends D.distinct ?_ ?_,?_⟩
  · intro i hi; unfold out data; split <;> omega
  · intro i hi j hj hn
    have hi' := (positive_mem.mp hi).1
    have hj' := (positive_mem.mp hj).1
    unfold out data; split_ifs <;> omega
  · intro i _; unfold proxy dummy; omega
  · intro i _ j _ hn; unfold proxy dummy; omega
  · intro x hx y hy
    obtain ⟨u,hu,hx⟩ := (D.mem_ordinary x).mp hx
    obtain ⟨j,hj,hy⟩ := (D.mem_special y).mp hy
    unfold proxy dummy at hy
    unfold out data at hx
    split at hx <;> omega

theorem bridge_odd (x : ℕ) (hx : x ∈ ends D.build.bridges) : x % 2 = 1 := by
  change x ∈ ends (D.ordinary ++ D.special) at hx
  rw [ends_append,List.mem_append,D.mem_ordinary,D.mem_special] at hx
  rcases hx with ⟨u,hu,h⟩|⟨j,hj,h⟩
  · unfold out data at h; split at h <;> omega
  · unfold proxy dummy at h; omega

theorem name_child {i : ℕ} (hi : i ∈ D.children) :
    D.name i 1 = dummy i := by simp [name,D.child_ne hi]

theorem root_loc {i : ℕ} (hi : i ∈ D.children) : D.loc 0 i = proxy i := by simp [loc,hi]

theorem no_collision (i j : ℕ) :
    (proxy i = proxy j ∨ proxy i = dummy j ∨ dummy i = proxy j ∨ dummy i = dummy j) ↔ i = j := by
  unfold proxy dummy; omega

theorem terminals {i u : ℕ} (hi : i ∈ D.shape.board.rings)
    (hu : u < (D.word i).n) (hne : u ≠ 0) : D.name i u ∈ D.build.base := by
  by_cases hi0 : i = 0
  · subst i
    exact (D.base_mem _).mpr (.inr (.inl ⟨u,⟨by omega,hu⟩,.inl (by simp [name,hne])⟩))
  · have hc := (D.shape.board.mem_rings.mp hi).resolve_left hi0
    by_cases h1 : u = 1
    · subst u
      exact (D.base_mem _).mpr (.inr (.inr ⟨i,hc,.inr (D.name_child hc)⟩))
    · simp only [name,ite_eq_right hne,ite_eq_right hi0,ite_eq_right h1]
      exact D.data_base (D.input_lt hc ((reads_mem (D.width _ hc)).mpr ⟨by omega,hu⟩))

theorem fixed_base {i : ℕ} (hi : i ∈ ends D.build.fixed) : i ∈ D.build.base := by
  change i ∈ ends (rename data D.fixed) at hi
  rw [rename_ends] at hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  exact D.data_base (List.mem_range.mp (D.distribute.mem_iff.mp (List.mem_append_left _ hu)))

theorem separates {e : Wire} (he : e ∈ D.build.fixed ++ D.build.bridges) (j : ℕ) :
    (e.1 = proxy j ∨ e.1 = dummy j) ↔ (e.2 = proxy j ∨ e.2 = dummy j) := by
  change e ∈ rename data D.fixed ++ (D.ordinary ++ D.special) at he
  simp only [List.mem_append,rename,ordinary,special] at he
  rcases he with h|h|h <;> obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  · simp only [data,proxy,dummy]; split_ifs <;> grind
  · simp only [data,out,proxy,dummy]; split <;> omega
  · simp only [proxy,dummy]; omega

end Scheme

end SmithOdd.Hub
