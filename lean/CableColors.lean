import Coverage
/-! Exact color equations for the six-contact permutations. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape

def send (p : Color ℕ) (x n : ℕ) := (List.range' x n).map p
def groups (k n : ℕ) (b : Bool) := (List.range n).flatMap (fun j => signal (k+6*j) b)

theorem zip_color (t : Color ℕ) (A B : List ℕ) (h : A.length = B.length) :
    Respects (A.zip B) t ↔ A.map t = B.map t := by
  induction A generalizing B with
  | nil => cases B <;> simp_all [Respects]
  | cons x A ih =>
    cases B with
    | nil => simp at h
    | cons y B =>
      change Respects ((x,y) :: A.zip B) t ↔ _
      rw [respects_cons,ih B (by simpa using h),List.map_cons,List.map_cons,List.cons.injEq]

theorem group_cons (k n : ℕ) (b : Bool) :
    groups k (n+1) b = signal k b ++ groups (k+6) n b := by
  rw [groups,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,groups]
  simp only [Nat.mul_zero,Nat.add_zero]
  congr 1
  apply List.flatMap_congr
  intro j _
  rw [show k+6*(j+1) = k+6+6*j by omega]

theorem send_add (p : Color ℕ) (x n m : ℕ) : send p x (n+m) = send p x n ++ send p (x+n) m := by
  rw [send,←List.range'_append_1,List.map_append]; rfl

theorem signal_iff (p : Color ℕ) (k : ℕ) (b : Bool) :
    Respects (signal k b) p ↔ if b then
      p k = p (k+3) ∧ p (k+2) = p (k+5) ∧ p (k+4) = p (k+1)
    else p k = p (k+1) ∧ p (k+2) = p (k+3) ∧ p (k+4) = p (k+5) := by
  cases b <;> simp [signal,Respects]

set_option maxHeartbeats 600000 in
theorem six_color (p f : Color ℕ) (k d : ℕ) (r n b : Bool)
    (he : send p k 6 = (six d r n).map f) :
    Respects (signal k b) p ↔ Respects (signal d (b ^^ n)) f := by
  have hs : send p k 6 = [p k,p (k+1),p (k+2),p (k+3),p (k+4),p (k+5)] := rfl
  rw [hs] at he
  rw [signal_iff,signal_iff]
  cases r <;> cases n <;> cases b <;> simp [six] at he ⊢ <;> grind

theorem cables_color (p f : Color ℕ) (k x : ℕ) (b : Bool) (B : List Read)
    (he : send p k (6*B.length) = (cables x B).map f) :
    Respects (groups k B.length b) p ↔
    ∀ s ∈ B, Respects (signal s.1 (b ^^ s.2.2)) f := by
  induction B generalizing k with
  | nil => simp [groups,Respects]
  | cons s B ih =>
    rw [List.length_cons,show 6*(B.length+1) = 6+6*B.length by omega,send_add,
      cables,List.flatMap_cons,List.map_append] at he
    have hl : (send p k 6).length = ((order6 x s).map f).length := by
      simp [order6,send,six_len]
    obtain ⟨hh,ht⟩ := List.append_inj he hl
    rw [List.length_cons,group_cons,respects_append,List.forall_mem_cons,ih (k+6) ht]
    exact and_congr_left fun _ => six_color p f k s.1 _ s.2.2 b hh

theorem more_color (Y I x : ℕ) (B : List Read) (t : Color ℕ) :
    Respects (more Y I x B) t ↔
    send (palette t I) 14 (6*B.length) = (cables x B).map (t ∘ dataPin Y) := by
  rw [more,zip_color _ _ _ (by simp [len_cables]),List.map_map,List.map_map]
  rfl

theorem send_congr {p f : Color ℕ} {k n : ℕ} (he : ∀ i, k ≤ i → i < k+n → p i = f i) :
    send p k n = send f k n :=
  List.map_congr_left fun i hi => (List.mem_range'_1.mp hi).elim (he i)

theorem feed_send (p : Color ℕ) (b : Bool) (k n : ℕ) (hk : 0 < k) :
    send (feed b p) k n = send p k n :=
  send_congr (fun i hi _ => ite_eq_right (by omega : i ≠ 0))

def assignList (k : ℕ) (L : List Bool) (i : ℕ) := L.getD (i-k) false

theorem assign_send (k : ℕ) (L : List Bool) : send (assignList k L) k L.length = L := by
  apply List.ext_getElem (by simp [send])
  intro i hi hj
  simp [send,List.getElem_range',assignList,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.cables_color
