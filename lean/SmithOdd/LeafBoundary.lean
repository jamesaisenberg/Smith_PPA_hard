module
public import SmithOdd.LeafRaw
public import SmithOdd.LeafIncidence
public import SmithOdd.LeafEvents

/-! Public check. Give the selector bit the last physical child
address in the enumeration. Every intervening right-hand field beyond
x is zero at the public check. -/
@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM
namespace Payload
open Pairing.Schedule

variable {a : Input} {c : CircuitCode} {ids : List ℕ} {b : ℕ → Bool}
    {u : Name} {e : Event a}

def spelling : Left a → Name
  | .original v => key v
  | .two d => true :: (d.lo ++ (d.hi ++ [false,true,false]))
  | .four d => false :: (d.lo ++ (d.hi ++ [true,false,false]))
  | .six d => true :: (d.lo ++ (d.hi ++ [true,true,false]))

/-- The trace input is the unpadded name. On the tape the first
field is inactive for color one, and the second is part of the trace. -/
def prefixField (l : Left a) :=
  if l.color then true :: zeroVertex (a.1+a.1+3) else spelling l

def fields (c : CircuitCode) (e : Event a) :=
  prefixField e.l ++ (evalCircuitOutputs c (spelling e.l) ++ [e.x])

def Record (ids : List ℕ) (c : CircuitCode) (b : ℕ → Bool) (e : Event a) :=
  (fields c e).length < ids.length ∧ ∀ i (hi : i < ids.length),
    (!b ids[i]) = if i+1 = ids.length then e.y else (fields c e).getD i false

theorem original (a : Input) (h : (word c u).length < ids.length) :
    Record ids c b (eventOf a u) ↔ Stores ids b (word c u) := by
  change ((word c u).length < ids.length ∧ ∀ i (hi : i < ids.length),
    (!b ids[i]) = if i+1 = ids.length then false else (word c u).getD i false) ↔ _
  rw [and_iff_right h,Stores]
  apply forall_congr'; intro i; apply forall_congr'; intro hi
  split
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (word c u).length ≤ i by omega)]
  · rfl

theorem spelling_length {l : Left a} (hl : l.ok) :
    (spelling l).length = a.1 + a.1 + 4 := by
  cases l with
  | original u =>
    change live a u at hl
    simp [spelling,key,hl.1]; omega
  | two d | four d | six d =>
    simp [spelling,adj_len d.valid,adj_len (adj_symm d.valid)]; omega

theorem prefix_length {l : Left a} (hl : l.ok) :
    (prefixField l).length = a.1 + a.1 + 4 := by
  unfold prefixField
  split
  · simp
  exact spelling_length hl

private theorem spell_key {l : Left a} (h : spelling l = key u)
    (hu : u.length = a.1) (hl : l.ok) : l = .original u := by
  cases l with
  | original v =>
    change live a v at hl
    have hv := (List.append_inj (List.cons.inj h).2 (hl.1.trans hu.symm)).1
    rw [hv]
  | two d | six d => simp [spelling,key] at h
  | four d =>
    have he := (List.append_inj (List.cons.inj h).2
      ((adj_len (adj_symm d.valid)).trans hu.symm)).2
    have hf := (List.append_inj he ((adj_len d.valid).trans hu.symm)).2
    cases hf

private theorem equal_prefix {s t p q : Name}
    (hs : s.length = t.length)
    (he : ∀ i, i < s.length → (s ++ p).getD i false = (t ++ q).getD i false) :
    s = t := by
  refine List.ext_getElem hs ?_
  intro i h₁ h₂
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left h₁,
    List.getElem?_append_left h₂,h₁,h₂] using he i h₁

/-- No other valid selected event can give the stored bits of an original leaf. -/
theorem Record.unique_original (hr : Record ids c b e) (hp : prior e)
    (hs : Stores ids b (word c u)) (hu : u.length = a.1) :
    e = eventOf a u := by
  have he (i : ℕ) (hi : i < (fields c e).length) :
      (fields c e).getD i false = (word c u).getD i false := by
    have hlt := hr.1
    have hj : i < ids.length := by omega
    rw [← hs i hj,hr.2 i hj,ite_eq_right (by omega)]
  have hk : prefixField e.l = key u := by
    refine equal_prefix (p := evalCircuitOutputs c (spelling e.l) ++ [e.x])
      (q := evalCircuitOutputs c (key u) ++ [true]) ?_ (fun i hi => he i ?_)
    · rw [prefix_length hp.1]; simp [key,hu]; omega
    · simp only [fields,List.length_append]; omega
  have hs' : spelling e.l = key u := by
    unfold prefixField at hk
    split at hk
    · cases hk
    exact hk
  have hl := spell_key hs' hu hp.1
  have hx : fields c e = word c u := by
    refine equal_prefix (p := []) (q := []) ?_ ?_
    · simp [fields,hk,hs',word]
    · simpa using he
  simp only [fields,hk,hs',word,List.append_cancel_left_eq,List.cons.injEq,and_true] at hx
  have hy : e.y = false := by
    have ho := hp.2
    rw [hl] at ho
    exact ((padded_choice _ _).mp ⟨ho,hx⟩).2
  cases e; simp_all [eventOf]

/-- Semantic meaning of the two lists of blocks adjacent to the test.
Both descriptions quantify over all valid L vertices. -/
structure Boundaries (a : Input) (ids : List ℕ) (c : CircuitCode) (b : ℕ → Bool)
    (F : Judge) (T : Table) (q : Pairing.Schedule.Event) : Prop where
  before : listPass F T (old q) ↔ ∃ e : Event a, Record ids c b e ∧ prior e
  after : listPass F T (new q) ↔ ∃ e : Event a, Record ids c b e ∧ prior e ∧ clause e = true

theorem Boundaries.change {F : Judge} {T : Table} {q : Pairing.Schedule.Event}
    (h : Boundaries a ids c b F T q)
    (room : ∀ v : Name, v.length = a.1 → (word c v).length < ids.length) :
    changed F T q ↔ ∃ v : Name, v.length = a.1 ∧ oddAt a v = true ∧ Stores ids b (word c v) := by
  rw [changed,h.before,h.after]
  constructor
  · intro hn
    by_contra hf
    apply hn
    constructor
    · rintro ⟨w,hr,hp⟩
      refine ⟨w,hr,hp,?_⟩
      cases hc : clause w with
      | true => rfl
      | false =>
        obtain ⟨hl,ho,he⟩ := (testChange_iff w).mp ⟨hp,hc⟩
        exact (hf ⟨_,hl,ho,(original a (room _ hl)).mp (he ▸ hr)⟩).elim
    · rintro ⟨w,hr,hp,_⟩; exact ⟨w,hr,hp⟩
  · rintro ⟨v,hl,ho,hs⟩ he
    have ht := (testChange_iff (eventOf a v)).mpr ⟨hl,ho,rfl⟩
    obtain ⟨w,hr,hp,hc⟩ := he.mp ⟨eventOf a v,(original a (room v hl)).mpr hs,ht.1⟩
    rw [hr.unique_original hp hs hl,ht.2] at hc
    contradiction

end Payload
end SmithOdd.Undirected
