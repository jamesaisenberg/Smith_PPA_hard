module
public import SmithOdd.StoragePoly
public import SmithOdd.Evaluate

/-! A child index is the odd root position it hides. Its list of reads
gives the first of six consecutive root contacts for each occurrence. -/
@[expose] public section
namespace SmithOdd.Hub
open Network Tape Pairing

structure Memory where
  root : Word
  children : List ℕ
  fixed : Pairing.Wiring
  occ : ℕ → List ℕ
  mode : ℕ → ℕ → Store.Mode
  distinct : children.Nodup
  hidden : ∀ j ∈ children, ∃ k < root.cmds.length, j = 2*k+3
  present : ∀ j ∈ children, 0 < (occ j).length
  coverage : (ends fixed ++ children.flatMap (fun j =>
    (occ j).flatMap (fun x => List.range' x 6))).Perm (List.range root.n)

namespace Memory
variable (M : Memory) {j i : ℕ}

def atIndex (j i : ℕ) := (M.occ j).getD i 0
def dir (j i : ℕ) := M.mode j (M.atIndex j i)
def input (j u : ℕ) := M.atIndex j ((u-2)/6) + (u-2)%6

def word (j : ℕ) :=
  if hj : j ∈ M.children then Store.word (M.present j hj) (M.dir j) else M.root

theorem child_word (hj : j ∈ M.children) :
    M.word j = Store.word (M.present j hj) (M.dir j) := dite_eq_left hj

@[simp] theorem root_word : M.word 0 = M.root := by
  have h : 0 ∉ M.children := by intro h; obtain ⟨_,_,e⟩ := M.hidden _ h; omega
  simp [word,h]

theorem read_labels (hj : j ∈ M.children) :
    reads (M.word j) = List.range' 2 (6*(M.occ j).length) := by
  rw [M.child_word hj]
  change (List.range (6*(M.occ j).length+2)).tail.tail = _
  rw [List.range_eq_range',List.range'_succ,List.range'_succ]; rfl

theorem input_shift (j i x : ℕ) (hx : x < 6) :
    M.input j (Store.shift i (2+x)) = M.atIndex j i + x := by
  unfold input Store.shift
  rw [ite_eq_right (by omega : ¬2+x < 2),
    show (6*i+(2+x)-2)/6 = i by omega, show (6*i+(2+x)-2)%6 = x by omega]

theorem input_chunk (j i : ℕ) :
    (List.range' (2+6*i) 6).map (M.input j) = List.range' (M.atIndex j i) 6 := by
  rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map]
  apply List.map_congr_left
  intro x hx
  change M.input j (2+6*i+x) = _
  rw [show 2+6*i+x = Store.shift i (2+x) by unfold Store.shift; split <;> omega]
  exact M.input_shift j i x (List.mem_range.mp hx)

theorem by_index {α : Type} (L : List ℕ) (k : ℕ → List α) :
    (List.range L.length).flatMap (fun i => k (L.getD i 0)) = L.flatMap k := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [List.getD_cons_succ,List.getD_cons_zero,List.flatMap_cons,ih]

theorem inputs (hj : j ∈ M.children) :
    (reads (M.word j)).map (M.input j) = (M.occ j).flatMap fun x => List.range' x 6 := by
  have h (n : ℕ) : (List.range' 2 (6*n)).map (M.input j) =
      (List.range n).flatMap fun i => List.range' (M.atIndex j i) 6 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,← List.range'_append_1,List.map_append,ih,M.input_chunk,
        List.range_succ,List.flatMap_append,List.flatMap_singleton]
  rw [M.read_labels hj,h]
  exact by_index (M.occ j) (fun x => List.range' x 6)

def scheme : Scheme where
  word := M.word
  children := M.children
  fixed := M.fixed
  input := M.input
  distinct := M.distinct
  hidden := by simpa only [M.root_word] using M.hidden
  width j hj := by
    rw [M.child_word hj]; change 1 < 6*(M.occ j).length+2; omega
  idle j hj := by rw [M.child_word hj]; exact Store.idle _ _
  distribute := by
    rw [M.root_word, List.flatMap_congr (fun j hj => M.inputs hj)]
    exact M.coverage

end Memory
end SmithOdd.Hub
