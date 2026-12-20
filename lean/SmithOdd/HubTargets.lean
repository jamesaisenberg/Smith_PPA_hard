module
public import SmithOdd.HubSupply

/-! Public events have target 0. Each nonzero target appears once and
receives the marker for that event as its physical child identifier. -/
@[expose] public section

namespace SmithOdd.Pairing.Schedule.Grid

def hiddenIds (t : Keys) := t.filter fun i => i != 0

def key (m t : Keys) (i : ℕ) := if i = 0 then 0 else m.getD (t.idxOf i) 0

def children (m t : Keys) := (hiddenIds t).map (key m t)

def logical (m t : Keys) (b : Setting) (i : ℕ) := value b (key m t i)

def recover (t : Keys) (bits : List Bool) (i : ℕ) :=
  if i = 0 then false else !(bits.tail.getD ((hiddenIds t).idxOf i) true)

def encode (m t : Keys) (v : Setting) (j : ℕ) := !v (t.getD (m.idxOf j) 0)

structure Targets (m t : Keys) : Prop where
  length : m.length = t.length
  unique : m.Nodup
  positive : 0 ∉ m
  distinct : (hiddenIds t).Nodup

variable {m t : Keys} {x y i j N : ℕ} {r : Rows} {Q P R : List Event} {q : Event}
  {T : Table} {B : Address}

@[simp] theorem hidden_mem : x ∈ hiddenIds t ↔ x ∈ t ∧ x ≠ 0 := by
  simp [hiddenIds]

@[simp] theorem key_zero (m t : Keys) : key m t 0 = 0 := by simp [key]

@[simp] theorem logical_zero (m t : Keys) (b : Setting) : logical m t b 0 = false := by
  simp [logical,value]

theorem idx_hidden (h : (hiddenIds t).Nodup) (hi : i < t.length) (hx : t[i] ≠ 0) :
    t.idxOf t[i] = i := by
  induction t generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      have hx' : t[i] ≠ 0 := hx
      have hn : a ≠ t[i] ∧ (hiddenIds t).Nodup := by
        by_cases ha : a = 0
        · subst a
          exact ⟨Ne.symm hx', by simpa [hiddenIds] using h⟩
        rw [show hiddenIds (a::t) = a :: hiddenIds t by simp [hiddenIds,ha],
          List.nodup_cons] at h
        exact ⟨fun he => h.1 (he.symm ▸ hidden_mem.mpr ⟨List.getElem_mem hi',hx'⟩),h.2⟩
      rw [List.getElem_cons_succ,List.idxOf_cons,ite_eq_right (by simpa using hn.1),
        ih hn.2 hi' hx']

namespace Targets
variable (h : Targets m t)
include h

theorem key_at (hi : i < m.length) (hx : t.getD i 0 ≠ 0) : key m t (t.getD i 0) = m[i] := by
  have ht : i < t.length := h.length ▸ hi
  rw [key,ite_eq_right hx]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,
    Option.getD_some] at hx ⊢
  rw [idx_hidden h.distinct ht hx,List.getElem?_eq_getElem hi]
  rfl

theorem idx (hx : x ∈ hiddenIds t) : m.idxOf (key m t x) = t.idxOf x := by
  obtain ⟨hm,hx⟩ := hidden_mem.mp hx
  have hi := List.idxOf_lt_length_iff.mpr hm
  have hm' : t.idxOf x < m.length := by rw [h.length]; exact hi
  simp [key,hx,List.getD_eq_getElem?_getD,hm',h.unique.idxOf_getElem]

theorem marked (hx : x ∈ hiddenIds t) : key m t x ∈ m := by
  rw [← List.idxOf_lt_length_iff,h.idx hx,h.length]
  exact List.idxOf_lt_length_iff.mpr (hidden_mem.mp hx).1

theorem not_zero (hx : x ∈ hiddenIds t) : key m t x ≠ 0 :=
  fun he => h.positive (he ▸ h.marked hx)

theorem back (hx : x ∈ hiddenIds t) : t.getD (m.idxOf (key m t x)) 0 = x := by
  have hi := List.idxOf_lt_length_iff.mpr (hidden_mem.mp hx).1
  simp [h.idx hx,List.getD_eq_getElem?_getD,hi,List.getElem_idxOf]

theorem inj (hx : x ∈ hiddenIds t) (hy : y ∈ hiddenIds t) (he : key m t x = key m t y) :
    x = y := by rw [← h.back hx,he,h.back hy]

theorem child (hy : y ∈ children m t) : y ∈ m := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h.marked hx

theorem nodup : (0 :: children m t).Nodup := by
  rw [List.nodup_cons]
  exact ⟨fun he => h.positive (h.child he),
    (List.nodup_map_iff_inj_on h.distinct).mpr (fun _ hx _ hy => h.inj hx hy)⟩

theorem child_iff (hi : i < m.length) : m[i] ∈ children m t ↔ t.getD i 0 ≠ 0 := by
  constructor
  · intro hh
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hh
    have hb := h.back hx
    rw [he,h.unique.idxOf_getElem] at hb
    exact hb ▸ (hidden_mem.mp hx).2
  · intro hh
    have ht : i < t.length := by rw [← h.length]; exact hi
    exact List.mem_map.mpr ⟨t.getD i 0,hidden_mem.mpr ⟨by
      simp [List.getD_eq_getElem?_getD,ht],hh⟩,h.key_at hi hh⟩

theorem on_bit (b : Setting) (hx : x ∈ hiddenIds t) :
    logical m t b x = !b (key m t x) := by simp [logical,value,h.not_zero hx]

theorem absent (hx : x ∉ hiddenIds t) : key m t x = 0 := by
  by_cases hz : x = 0
  · simp [hz]
  have hh : x ∉ t := fun hm => hx (hidden_mem.mpr ⟨hm,hz⟩)
  simp [key,hz,List.idxOf_eq_length_iff.mpr hh,List.getD_eq_getElem?_getD,← h.length]

theorem decode (b : Setting) : recover t (false :: (children m t).map b) = logical m t b := by
  funext x
  by_cases hx : x ∈ hiddenIds t
  · rw [h.on_bit b hx,recover,ite_eq_right (hidden_mem.mp hx).2]
    have hi := List.idxOf_lt_length_iff.mpr hx
    simp [children,List.getD_eq_getElem?_getD,hi,List.getElem_idxOf]
  simp [recover,logical,value,h.absent hx,List.getD_eq_getElem?_getD,
    List.idxOf_eq_length_iff.mpr hx,children]

theorem encoded (v : Setting) (hv : v 0 = false) (hx : x ∈ 0 :: t) :
    logical m t (encode m t v) x = v x := by
  by_cases hz : x = 0
  · simp [hz,hv]
  have hh := hidden_mem.mpr ⟨(List.mem_cons.mp hx).resolve_left hz,hz⟩
  rw [h.on_bit _ hh,encode,h.back hh,Bool.not_not]

theorem same {b c : Setting} :
    (∀ y ∈ children m t, b y = c y) ↔ logical m t b = logical m t c := by
  constructor
  · intro he
    rw [← h.decode b,← h.decode c,List.map_inj_left.mpr he]
  intro he y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have hb := congrFun he x
  simpa only [h.on_bit _ hx,Bool.not_not] using congrArg Bool.not hb

end Targets

theorem Listed.assign (h : Listed N r t) (m : Keys) :
    Listed N (Grid.assign r (key m t)) (children m t) := by
  have aux {x : ℕ} (hx : x ∈ 0 :: t) : key m t x ∈ 0 :: children m t := by
    by_cases hz : x = 0
    · simp [hz]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem
      (hidden_mem.mpr ⟨(List.mem_cons.mp hx).resolve_left hz,hz⟩))
  intro i hi
  have hh := h i hi
  exact ⟨aux hh.1,aux hh.2.1,aux hh.2.2⟩

theorem occ_assign (h : x ∈ occ N r y) (f : ℕ → ℕ) : x ∈ occ N (assign r f) (f y) := by
  obtain ⟨i,hi,hm⟩ := occ_mem.mp h
  refine occ_mem.mpr ⟨i,hi,?_⟩
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [assign]

theorem marks_length (B : Address) (T : Table) (Q : List Event) :
    (marks B T Q).length = Q.length := by simp [marks_site]

theorem targets (B : Address) (T : Table) (hl : t.length = Q.length) (hn : (hiddenIds t).Nodup) :
    Targets (marks B T Q) t := by
  refine ⟨(marks_length B T Q).trans hl.symm,marks_nodup _ _ _,?_,hn⟩
  intro hz
  obtain ⟨_,_,_,_,he⟩ := marks_mem.mp hz
  unfold marker at he
  omega

theorem mark_at (B : Address) (T : Table) (he : Q = P ++ q :: R) :
    (marks B T Q).getD P.length 0 = marker B (beforeJobs T P q) := by
  subst Q
  simp [marks_site,List.getD_eq_getElem?_getD,site_at]

theorem mark_idx (B : Address) (T : Table) (he : Q = P ++ q :: R) :
    (marks B T Q).idxOf (marker B (beforeJobs T P q)) = P.length := by
  have hi : P.length < (marks B T Q).length := by simp [marks_length,he]
  rw [← mark_at B T he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
    (marks_nodup _ _ _).idxOf_getElem]

theorem is_child (h : Targets (marks B T Q) t) (he : Q = P ++ q :: R) :
    marker B (beforeJobs T P q) ∈ children (marks B T Q) t ↔ t.getD P.length 0 ≠ 0 := by
  have hi : P.length < (marks B T Q).length := by simp [marks_length,he]
  rw [← mark_at B T he,List.getD_eq_getElem?_getD (l := marks B T Q),
    List.getElem?_eq_getElem hi,Option.getD_some,h.child_iff]

end SmithOdd.Pairing.Schedule.Grid
