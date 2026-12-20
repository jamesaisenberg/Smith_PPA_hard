module
public import SmithOdd.ReadMarked
public import SmithOdd.MixedRead

/-! Project the return from the last spatial interval. A list of
six-contact reads in increasing order is traversed from right to left. -/
@[expose] public section
namespace SmithOdd.Undirected.ReturnPath
open Network Pairing Pairing.Schedule Tape Hub Hub.ReadPlan Hub.ReadChain Hub.ReadChain.Diagram

def baseAt (j : ℕ) := 38+6*j
def level : ℕ → ℕ
  | 0 => 37
  | j+1 => baseAt j

def exterior (n : ℕ) := skeleton (List.replicate n true)

theorem next (n : ℕ) : exterior (n+1) = (exterior n).push true := by
  simp [exterior,skeleton,show List.replicate (n+1) true = List.replicate n true ++ [true] by
    rw [← List.replicate_one,← List.replicate_add]]

theorem shape (n : ℕ) :
    (exterior n).last = level n ∧ (exterior n).size = baseAt n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [next,Diagram.push,level]
    simp [ih.2,baseAt]; omega

theorem monotone {m n : ℕ} (h : m ≤ n) : (exterior m).pairs ⊆ (exterior n).pairs := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    rw [next]
    exact fun _ he => List.mem_append_left _ (ih he)

theorem connect {j n : ℕ} (h : j < n) :
    (level j,baseAt j+5) ∈ (exterior n).wires ∧
    (baseAt j+1,baseAt j+2) ∈ (exterior n).wires ∧
    (baseAt j+3,baseAt j+4) ∈ (exterior n).wires := by
  have hs : (exterior (j+1)).pairs ⊆ (exterior n).wires :=
    fun _ he => List.mem_cons_of_mem _ (monotone h he)
  rw [next,Diagram.push,(shape j).1,(shape j).2] at hs
  exact ⟨hs (List.mem_append_right _ List.mem_cons_self),
    hs (List.mem_append_right _ (by simp)),hs (List.mem_append_right _ (by simp))⟩

def mark : List ℕ → ℕ → ℕ
  | [], _ => 37
  | u :: L, i => if i < u then baseAt L.length
      else if i < u+6 then baseAt L.length + (i-u) else mark L i

def Spaced (L : List ℕ) := L.Pairwise fun u v => u+6 ≤ v

variable {L : List ℕ} {i j k n : ℕ}

theorem at_start (h : ∀ u ∈ L, i ≤ u) : mark L i = level L.length := by
  cases L with
  | nil => rfl
  | cons u L =>
    have := h _ List.mem_cons_self
    rw [mark,List.length_cons,level]
    split_ifs <;> omega

theorem at_end (h : ∀ u ∈ L, u+6 ≤ i) : mark L i = 37 := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    have := h _ List.mem_cons_self
    rw [mark,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))

theorem gap (hij : i ≤ j) (h : ∀ u ∈ L, u+6 ≤ i ∨ j < u) : mark L i = mark L j := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    have := h _ List.mem_cons_self
    rw [mark,mark]
    have he := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    split_ifs <;> first | rfl | exact he | omega

theorem on_read (h : Spaced L) (hj : j < L.length) (hk : k < 6) :
    mark L (L[j]+k) = baseAt (L.length-(j+1))+k := by
  induction L generalizing j with
  | nil => contradiction
  | cons u L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    cases j with
    | zero =>
      simp only [mark,List.getElem_cons_zero,List.length_cons,Nat.add_sub_cancel]
      split_ifs <;> omega
    | succ j =>
      have ht : j < L.length := Nat.lt_of_succ_lt_succ hj
      have := ha _ (List.getElem_mem ht)
      rw [List.getElem_cons_succ,mark,ite_eq_right (by omega),ite_eq_right (by omega),
        List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih hb ht

def adjacent (n a b : ℕ) : Prop :=
  a = b ∨ (a,b) ∈ (exterior n).wires ∨ (b,a) ∈ (exterior n).wires

theorem step_pair (hs : Spaced L) (hn : L.length ≤ n)
    (hi : ∀ u ∈ L, i < u ∨ u+5 ≤ i ∨ i = u+1 ∨ i = u+3) :
    adjacent n (mark L i) (mark L (i+1)) := by
  induction L with
  | nil => exact .inl rfl
  | cons u L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    have hh : L.length < n := hn
    obtain ⟨h0,h1,h2⟩ := connect hh
    rcases hi u List.mem_cons_self with h|h|h|h
    · left
      rw [mark,ite_eq_left h,mark]
      split_ifs <;> omega
    · rcases h.eq_or_lt with rfl|ht
      · right; right
        rw [mark,mark,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_left (by omega),at_start (i := u+5+1) ha,Nat.add_sub_cancel_left]
        exact h0
      rw [mark,mark,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact ih hb hh.le (fun _ hm => hi _ (List.mem_cons_of_mem _ hm))
    · subst i
      right; left
      simp only [mark]
      split_ifs <;> (convert h1 using 2 <;> omega)
    · subst i
      right; left
      simp only [mark]
      split_ifs <;> (convert h2 using 2 <;> omega)

end SmithOdd.Undirected.ReturnPath
