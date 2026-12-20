module
public import SmithOdd.Assembly
public import SmithOdd.Relabel
public import SmithOdd.Child

/-! A storage word updates a list of six-contact reads in order.
The first bit of a mode selects a special read. Otherwise the second
bit says whether the read precedes the active block. -/
@[expose] public section
namespace SmithOdd.Pairing.Store
open Network Tape

abbrev Mode := Bool × Bool

def code (m : Mode) : Wiring :=
  if m.1 then [(5,4),(3,2),(1,4),(6,7),(4,3),(1,7)]
  else if m.2 then [(5,4),(3,2),(7,6),(1,4)]
  else [(2,3),(4,5),(6,7),(1,3)]

def outside (m : Mode) : Wiring :=
  if m.1 then [(0,7),(1,2),(3,5),(4,6)]
  else if m.2 then [(0,2),(1,7),(3,4),(5,6)]
  else [(0,7),(1,2),(3,4),(5,6)]

theorem spec (m : Mode) : childCheck (outside m) (code m) = true := by
  rcases m with ⟨_|_,_|_⟩
  · exact forward_read
  · exact backward_read
  · exact special_read
  · exact special_read

theorem long (m : Mode) : 4 ≤ (code m).length := by
  rcases m with ⟨_|_,_|_⟩ <;> decide +kernel

theorem legal (m : Mode) : legalWord initial8 (code m) = true := by
  have h := spec m
  simp only [childCheck,Bool.and_eq_true] at h
  exact h.1.1.2

theorem pass (m : Mode) (k : ℕ) : Passes 8 (stateAt initial8 (code m) k) (outside m) := by
  have h := spec m
  simp only [childCheck,Bool.and_eq_true,List.all_eq_true] at h
  exact oneCircuit_sound (h.2 _ (state_mem _ _ k)).2

def cell (b : Bool) : Wiring := (0,1) :: signal 2 b

theorem cell_matches (b : Bool) : Matches 8 (cell b) := by
  apply matching_sound
  cases b <;> decide +kernel

theorem final (m : Mode) : SameMates ((code m).foldl step initial8) (cell true) := by
  have e : same 8 ((code m).foldl step initial8) (cell true) = true := by
    rcases m with ⟨_|_,_|_⟩ <;> decide +kernel
  intro i
  by_cases hi : i < 8
  · exact beq_iff_eq.mp (List.all_eq_true.mp e i (List.mem_range.mpr hi))
  · rw [(absent (mt (run_matches (show Matches 8 initial8 from cell_matches false) (legal m)).mem.mp hi)).2,
        (absent (mt (cell_matches true).mem.mp hi)).2]

def shift (i x : ℕ) := if x < 2 then x else 6*i+x

theorem inj (i : ℕ) : Function.Injective (shift i) := by
  intro x y h; unfold shift at h; split_ifs at h <;> omega

def piece (i : ℕ) (b : Bool) := rename (shift i) (signal 2 b)
def localW (i : ℕ) (b : Bool) := rename (shift i) (cell b)
def moves (m : ℕ → Mode) (i : ℕ) := rename (shift i) (code (m i))
def entries (L : List ℕ) (b : Bool) := L.flatMap fun i => piece i b
def commands (m : ℕ → Mode) (L : List ℕ) := L.flatMap (moves m)
def raw (P S : List ℕ) : Wiring := (0,1) :: (entries P true ++ entries S false)
def others (P S : List ℕ) := entries P true ++ entries S false

def localAt (m : ℕ → Mode) (i k : ℕ) :=
  rename (shift i) (stateAt initial8 (code (m i)) k)

theorem piece_eq (i : ℕ) (b : Bool) : piece i b = signal (6*i+2) b := by
  cases b <;> rfl

theorem end_piece (i : ℕ) (b : Bool) :
    (ends (piece i b)).Perm (List.range' (6*i+2) 6) := by
  have he : (ends (signal 2 b)).Perm (List.range' 2 6) := by
    cases b
    · exact .refl _
    · exact List.Perm.of_eq (rfl : ends (signal 2 true) = [2,5,4,7,6,3]) |>.trans
        (by decide +kernel)
  rw [piece,rename_ends]
  exact he.map (shift i)

theorem end_range (n : ℕ) (b : Bool) :
    (ends (entries (List.range n) b)).Perm (List.range' 2 (6*n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.range_succ,entries,List.flatMap_append,List.flatMap_singleton,ends_append]
    have he := ih.append (end_piece n b)
    rw [show 6*n+2 = 2+6*n by omega,List.range'_append_1] at he
    exact he

theorem start (n : ℕ) : Matches (6*n+2) (raw [] (List.range n)) := by
  have he := List.Perm.cons 0 (.cons 1 (end_range n false))
  rw [Matches,List.range_eq_range' (n := 6*n+2),List.range'_succ,List.range'_succ]; exact he


variable {n i : ℕ} {P S : List ℕ} {m : ℕ → Mode}

theorem raw_matches (hr : P ++ S = List.range n) :
    Matches (6*n+2) (raw P S) := by
  have hp (L : List ℕ) : (ends (entries L true)).Perm (ends (entries L false)) := by
    induction L with
    | nil => exact .refl _
    | cons x L ih =>
      simp only [entries,List.flatMap_cons,ends_append]
      exact ((end_piece x true).trans (end_piece x false).symm).append ih
  apply List.Perm.trans _ (start n)
  rw [← hr]
  change (0 :: 1 :: ends (entries P true ++ entries S false)).Perm
    (0 :: 1 :: ends (entries (P ++ S) false))
  rw [show entries (P ++ S) false = entries P false ++ entries S false from List.flatMap_append,
    ends_append,ends_append]
  exact .cons 0 (.cons 1 ((hp P).append_right _))

theorem local_sparse (i : ℕ) (b : Bool) : Sparse (localW i b) :=
  Sparse.rename_of ⟨(cell_matches b).nodup,List.mem_cons_self⟩ (inj i) rfl

theorem local_legal (m : ℕ → Mode) (i : ℕ) :
    legalWord (localW i false) (moves m i) = true :=
  (rename_legalWord (inj i) rfl _ _).trans (legal (m i))

theorem local_final (m : ℕ → Mode) (i : ℕ) :
    SameMates ((moves m i).foldl step (localW i false)) (localW i true) := by
  rw [moves,localW,rename_fold (inj i) rfl]
  exact (final (m i)).rename_eq (inj i)

def context (P : List ℕ) (i : ℕ) (S : List ℕ) (b : Bool) :=
  localW i b ++ others P S

theorem perm_before (P : List ℕ) (i : ℕ) (S : List ℕ) :
    (raw P (i :: S)).Perm (context P i S false) := by
  change ((0,1)::(entries P true ++ entries (i::S) false)).Perm
    ((0,1)::(piece i false ++ (entries P true ++ entries S false)))
  rw [show entries (i::S) false = piece i false ++ entries S false from rfl,
    ← List.append_assoc,← List.append_assoc]
  exact .cons _ (List.perm_append_comm.append_right _)

theorem perm_after (P : List ℕ) (i : ℕ) (S : List ℕ) :
    (raw (P ++ [i]) S).Perm (context P i S true) := by
  change ((0,1)::(entries (P ++ [i]) true ++ entries S false)).Perm
    ((0,1)::(piece i true ++ (entries P true ++ entries S false)))
  rw [show entries (P ++ [i]) true = entries P true ++ piece i true by
    simp [entries],← List.append_assoc]
  exact .cons _ (List.perm_append_comm.append_right _)

theorem ctx_matches (hr : P ++ i :: S = List.range n) (b : Bool) :
    Matches (6*n+2) (context P i S b) := by
  cases b with
  | false => exact ((perm_before P i S).symm.flatMap_right _).trans (raw_matches hr)
  | true =>
    have h : (P ++ [i]) ++ S = List.range n := by simpa
    exact ((perm_after P i S).symm.flatMap_right _).trans (raw_matches h)

theorem ctx_disjoint (hr : P ++ i :: S = List.range n) :
    List.Disjoint (ends (localW i false)) (ends (others P S)) := by
  have h := (ctx_matches hr false).nodup
  rw [context,ends_append,List.nodup_append] at h
  exact fun _ ha hb => h.2.2 _ ha _ hb rfl

theorem local_run (hr : P ++ i :: S = List.range n) (m : ℕ → Mode) :
    legalWord (context P i S false) (moves m i) = true ∧
    SameMates ((moves m i).foldl step (context P i S false)) (raw (P ++ [i]) S) := by
  obtain ⟨hl,he⟩ := frame_run (local_sparse i false) (local_legal m i) (ctx_disjoint hr)
  refine ⟨hl,?_⟩
  rw [context,he]
  exact ((local_final m i).extra ((local_sparse i false).run (local_legal m i)).1
    (local_sparse i true) _).trans
    (SameMates.perm (perm_after P i S).symm (ctx_matches hr true).nodup)


def init (n : ℕ) := raw [] (List.range n)
def program (n : ℕ) (m : ℕ → Mode) := commands m (List.range n)

theorem initial (n : ℕ) : Matches (6*n+2) (init n) := start n

theorem after_reads (hr : P ++ S = List.range n) (m : ℕ → Mode) :
    legalWord (init n) (commands m P) = true ∧
    SameMates ((commands m P).foldl step (init n)) (raw P S) := by
  induction P using List.reverseRecOn generalizing S with
  | nil =>
    simp only [List.nil_append] at hr; subst S
    exact ⟨rfl,.refl _⟩
  | append_singleton P i ih =>
    rw [List.append_assoc,List.singleton_append] at hr
    obtain ⟨hl,hs⟩ := ih hr
    have hw := run_matches (initial n) hl
    have ht := hs.trans (SameMates.perm (perm_before P i S) (raw_matches hr).nodup)
    obtain ⟨ha,hb⟩ := local_run hr m
    obtain ⟨h1,_,h2⟩ := ht.symm.run (ctx_matches hr false) hw ha
    rw [show commands m (P ++ [i]) = commands m P ++ moves m i by simp [commands],
      legal_append,List.foldl_append]
    exact ⟨by simp [hl,h1],h2.symm.trans hb⟩

theorem finish (n : ℕ) (m : ℕ → Mode) :
    legalWord (init n) (program n m) = true ∧
    SameMates ((program n m).foldl step (init n)) (raw (List.range n) []) :=
  after_reads (List.append_nil _) m

theorem closing (hn : 0 < n) (m : ℕ → Mode) :
    Closing (6*n+2) (init n) (program n m) := by
  refine ⟨initial n,(finish n m).1,?_,((finish n m).2 0).trans rfl⟩
  obtain ⟨i,L,h⟩ := List.exists_cons_of_ne_nil (List.range_ne_nil.mpr hn.ne')
  simp only [program,commands,h,List.flatMap_cons,List.length_append,moves,rename,List.length_map]
  have := long (m i); omega

def word (hn : 0 < n) (m : ℕ → Mode) := (closing hn m).word

theorem last_match (n : ℕ) : Matches (6*n+2) (raw (List.range n) []) :=
  raw_matches (List.append_nil _)

theorem endpoint (hn : 0 < n) (m : ℕ → Mode) (b : Bool) (f : Color ℕ) :
    Respects ((word hn m).row ((word hn m).endIndex b)) f ↔
      f 0 = f 1 ∧ Respects (entries (List.range n) (!b)) f := by
  unfold word Hub.Word.endIndex
  rw [Closing.row]
  cases b with
  | true => exact respects_cons
  | false =>
    have hl := (closing hn m).length
    simp only [Bool.false_eq_true,ite_false,stateAt,List.take_of_length_le (show
      (program n m).length ≤ (closing hn m).word.cmds.length+3 by omega)]
    have hp := (finish n m).2.color_iff
      ⟨(run_matches (initial n) (finish n m).1).nodup,
       (run_matches (initial n) (finish n m).1).mem.mpr (by omega)⟩
      ⟨(last_match n).nodup,List.mem_cons_self⟩ f
    rw [hp,raw,respects_cons]
    simp [entries]

theorem idle (hn : 0 < n) (m : ℕ → Mode) (b : Bool) (f : Color ℕ)
    (h : Respects ((word hn m).row ((word hn m).endIndex b)) f) : f 0 = f 1 :=
  ((endpoint hn m b f).mp h).1


theorem at_read (hr : P ++ i :: S = List.range n) (m : ℕ → Mode) (k : ℕ)
    (hk : k ≤ (moves m i).length) (f : Color ℕ) :
    Respects (stateAt (init n) (program n m) ((commands m P).length+k)) f ↔
      Respects (others P S) f ∧ Respects (stateAt initial8 (code (m i)) k) (f ∘ shift i) := by
  have he : program n m = commands m P ++ moves m i ++ commands m S := by
    unfold program commands; rw [← hr,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have ht : (program n m).take ((commands m P).length+k) = commands m P ++ (moves m i).take k := by
    rw [he,List.take_append_of_le_length (by simp [hk]),List.take_append]
    simp
  obtain ⟨hl,hs⟩ := after_reads hr m
  have hw := run_matches (initial n) hl
  have hctx := ctx_matches hr false
  have ha := hs.trans (SameMates.perm (perm_before P i S) (raw_matches hr).nodup)
  have hlt := legal_take (local_run hr m).1 k
  obtain ⟨_,hg,hm⟩ := ha.symm.run hctx hw hlt
  have hp := run_matches hctx hlt
  rw [stateAt,ht,List.foldl_append,hm.symm.color_iff
    ⟨hg.nodup,hg.mem.mpr (by omega)⟩ ⟨hp.nodup,hp.mem.mpr (by omega)⟩,context,
      (frame_run (local_sparse i false) (legal_take (local_legal m i) k) (ctx_disjoint hr)).2,
      respects_append,and_comm]
  change Respects (others P S) f ∧ Respects (stateAt (rename (shift i) initial8)
    (rename (shift i) (code (m i))) k) f ↔ _
  rw [rename_state (inj i) rfl,rename_respects]

theorem locate (m : ℕ → Mode) (L : List ℕ) (hne : L ≠ []) (r : ℕ)
    (hr : r ≤ (commands m L).length) :
    ∃ P i S k, P ++ i :: S = L ∧ r = (commands m P).length+k ∧ k ≤ (moves m i).length := by
  induction L generalizing r with
  | nil => contradiction
  | cons i L ih =>
    rw [show commands m (i::L) = moves m i ++ commands m L from rfl,List.length_append] at hr
    by_cases hk : r ≤ (moves m i).length
    · exact ⟨[],i,L,r,rfl,(Nat.zero_add _).symm,hk⟩
    have hn : L ≠ [] := by rintro rfl; simp [commands] at hr; omega
    obtain ⟨P,j,S,k,hp,he,hl⟩ := ih hn (r-(moves m i).length) (by omega)
    refine ⟨i::P,j,S,k,by simp [hp],?_,hl⟩
    rw [show commands m (i::P) = moves m i ++ commands m P from rfl,List.length_append]
    omega

theorem row (hn : 0 < n) (m : ℕ → Mode) (r : ℕ) :
    ∃ P i S k, P ++ i :: S = List.range n ∧
      (∀ f, Respects ((word hn m).row r) f ↔
        Respects (others P S) f ∧ Respects (stateAt initial8 (code (m i)) k) (f ∘ shift i)) := by
  obtain ⟨P,i,S,k,hr,he,hk⟩ := locate m (List.range n)
    (List.range_ne_nil.mpr hn.ne') (min r (program n m).length) (Nat.min_le_right _ _)
  refine ⟨P,i,S,k,hr,fun f => ?_⟩
  have ht : stateAt (init n) (program n m) r =
      stateAt (init n) (program n m) (min r (program n m).length) := by
    rcases le_total r (program n m).length with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,stateAt,stateAt,List.take_length,List.take_of_length_le h]
  rw [word,Closing.row,ht,he,at_read hr _ _ hk]

end SmithOdd.Pairing.Store
