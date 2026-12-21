module
public import SmithOdd.LeafOpening
public import SmithOdd.SelectorOwnership

/-! D6 with open pairs. A reserved terminal pair is a direct wire
in both the abstract and the emitted matching. Remove every such pair
on both sides and allow independent colors at the exposed ends. -/
@[expose] public section
namespace SmithOdd.Hub.Word
open Network Pairing Function

def omitPairs (K E : Pairing.Wiring) := E.filter fun e => !(decide (e ∈ K))

private theorem remove_pairs {E K : Pairing.Wiring} (hd : (ends E).Nodup)
    (hk : K ⊆ E) {f g : Color ℕ}
    (onK : ∀ i ∈ ends K, g i = false)
    (offK : ∀ i, i ∉ ends K → g i = f i) :
    Respects (omitPairs K E) f ↔ Respects E g := by
  let p := fun e => decide (e ∈ K)
  have hp : (E.filter p ++ omitPairs K E).Perm E := List.filter_append_perm p E
  have hs : (ends (E.filter p ++ omitPairs K E)).Perm (ends E) := hp.flatMap_right _
  rw [ends_append] at hs
  have hn := (List.nodup_append.mp (hs.nodup_iff.mpr hd)).2.2
  have he (i) (hi : i ∈ ends (omitPairs K E)) : g i = f i := by
    apply offK
    intro hx
    obtain ⟨e,hm,hh⟩ := List.mem_flatMap.mp hx
    exact hn i (List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨hk hm,decide_eq_true hm⟩,hh⟩) i hi rfl
  rw [← respects_congr he]
  constructor
  · intro h e hm
    by_cases h' : e ∈ K
    · rw [onK _ (List.mem_flatMap.mpr ⟨e,h',by simp⟩),
        onK _ (List.mem_flatMap.mpr ⟨e,h',by simp⟩)]
    exact h e (List.mem_filter.mpr ⟨hm,by simp [h']⟩)
  · exact fun h e hm => h e (List.mem_filter.mp hm).1

variable (w : Word)

def localWires := w.wires (w.n+·) id

def combine (f t : Color ℕ) (i : ℕ) := if i < w.n then f i else t (i-w.n)

theorem local_nd : (ends w.localWires).Nodup := by
  apply (w.ends_perm (w.n+·) id).nodup_iff.mpr
  rw [contacts,List.map_id_fun,List.nodup_append]
  refine ⟨List.nodup_range.tail,List.nodup_range.tail.map (fun _ _ h => Nat.add_left_cancel h),?_⟩
  intro i hi j hj
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hj
  have hh := (positive_mem.mp hi).2
  omega

theorem combine_colors (f t : Color ℕ) :
    t 0 = f 0 ∧ Respects w.localWires (w.combine f t) ↔ w.Colors f t := by
  have h0 : w.combine f t (id 0) = f 0 := ite_eq_left w.pos
  have ht : w.combine f t ∘ (w.n+·) = t := by funext i; simp [combine]
  have he := w.wire_iff (w.n+·) id (w.combine f t)
  rw [h0,show w.combine f t (w.n+0) = t 0 from congrFun ht 0,ht] at he
  exact he.trans (w.colors_congr (fun _ hi => ite_eq_left hi) (fun _ _ => rfl))

structure Reserved (K : Pairing.Wiring) : Prop where
  initially : K ⊆ w.W
  nonzero : 0 ∉ ends K
  avoids : ∀ c ∈ w.first :: w.cmds, c.1 ∉ ends K

variable {w} {K : Pairing.Wiring}

namespace Reserved
variable (r : w.Reserved K)
include r

theorem emitted : K ⊆ w.localWires := by
  rintro ⟨i,j⟩ hij
  have h := Pairing.endpoints (W := K) (.inl hij)
  exact SelectorBlock.Ownership.ring_keeps (w.n+·) id
    (fun e => r.nonzero (e ▸ h.1)) (fun e => r.nonzero (e ▸ h.2))
    (r.initially hij) w.initial.nodup
    (fun c hc => ⟨fun e => r.avoids c hc (e ▸ h.1),fun e => r.avoids c hc (e ▸ h.2)⟩)

theorem abstract_row (k : ℕ) : K ⊆ w.inner k := by
  intro e he
  have h := Pairing.endpoints (W := K) (a := e.1) (b := e.2) (.inl he)
  have hs (W : Pairing.Wiring) (c : Wire) (hw : e ∈ W) (hc : c ∈ w.first :: w.cmds) :
      e ∈ step W c := by
    have h1 : e.1 ≠ 0 := fun eq => r.nonzero (eq ▸ h.1)
    have h2 : e.2 ≠ 0 := fun eq => r.nonzero (eq ▸ h.2)
    have h3 : e.1 ≠ c.1 := fun eq => r.avoids c hc (eq ▸ h.1)
    have h4 : e.2 ≠ c.1 := fun eq => r.avoids c hc (eq ▸ h.2)
    simp [step,removeAt,hw,h1.symm,h2.symm,h3.symm,h4.symm]
  have aux (L : List Wire) (W : Pairing.Wiring) (hw : e ∈ W) (hl : L ⊆ w.cmds) :
      e ∈ L.foldl step W := by
    induction L generalizing W with
    | nil => exact hw
    | cons c L ih =>
      exact ih _ (hs _ _ hw (List.mem_cons_of_mem _ (hl List.mem_cons_self)))
        (fun _ hm => hl (List.mem_cons_of_mem _ hm))
  exact aux _ _ (hs _ _ (r.initially he) List.mem_cons_self) (List.take_subset ..)

theorem small {i : ℕ} (hi : i ∈ ends K) : i < w.n := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hi
  exact w.initial.mem.mp (List.mem_flatMap.mpr ⟨e,r.initially he,h⟩)

/-- The open body's third pairing has independent dummy color q.
The abstract side uses q at the first argument, hence sends the dummy
down the wire to the second argument. The pivot also remains external. -/
theorem split_open {k : ℕ} (hk : k < w.cmds.length) (f : Color ℕ) (q : Bool) :
    Respects (omitPairs K (w.inner k)) (Tape.crossed 0 (target w.cmds k) f q) ↔
      ∃ t, (t 0 = f 0 ∧ Respects (omitPairs K w.localWires) (w.combine f t)) ∧
        Tape.Split w.cmds.length k q t := by
  let z : Color ℕ := fun i => if i ∈ ends K then false else f i
  have hn : target w.cmds k ∉ ends K := by
    simpa [target,List.getElem?_eq_getElem hk] using
      r.avoids w.cmds[k] (List.mem_cons_of_mem _ (List.getElem_mem hk))
  have he := remove_pairs ((middle_matches w.initial w.legal k).nodup) (r.abstract_row k)
    (g := Tape.crossed 0 (target w.cmds k) z q)
    (f := Tape.crossed 0 (target w.cmds k) f q)
    (fun i hi => by
      have h0 : i ≠ 0 := fun e => r.nonzero (e ▸ hi)
      have ht : i ≠ target w.cmds k := fun e => hn (e ▸ hi)
      simp [Tape.crossed,z,h0,ht,hi])
    (fun i hi => by simp [Tape.crossed,z,hn,update_apply,hi])
  rw [he,(w.spec.split_spec hk).1]
  apply exists_congr; intro t
  have hc := remove_pairs w.local_nd r.emitted (g := w.combine z t) (f := w.combine f t)
    (fun i hi => by simp [combine,r.small hi,z,hi])
    (fun i hi => by simp [combine,z,hi])
  rw [hc,show f 0 = z 0 by simp [z,r.nonzero],w.combine_colors]
  rfl

/-- Temporarily give all delegated contacts a common color to use the
closed emission lemma. Their original colors can be restored off the body. -/
theorem reset_open {k : ℕ} (hk : k < w.cmds.length) (f : Color ℕ) (q : Bool)
    (h : Respects (omitPairs K (w.inner k)) (Tape.crossed 0 (target w.cmds k) f q)) :
    ∃ t, w.Colors (fun i => if i ∈ ends K then false else f i) t ∧
      Tape.Split w.cmds.length k q t := by
  obtain ⟨t,⟨hz,hw⟩,hs⟩ := (r.split_open hk f q).mp h
  refine ⟨t,(w.combine_colors _ t).mp ⟨by simp [hz,r.nonzero],?_⟩,hs⟩
  exact (remove_pairs w.local_nd r.emitted
    (f := w.combine f t) (g := w.combine (fun i => if i ∈ ends K then false else f i) t)
    (fun i hi => by simp [combine,r.small hi,hi])
    (fun i hi => by simp [combine,hi])).mp hw

theorem anchor_open {k : ℕ} (hk : k < w.cmds.length) (c : Bool) (t : Color ℕ)
    (h0 : t 0 = c) (hw : Respects (omitPairs K w.localWires) (w.combine (fun _ => c) t))
    (hs : Tape.Split w.cmds.length k c t) :
    ∀ i < w.size, t i = c := by
  have full : Respects w.localWires (w.combine (fun _ => c) t) := by
    intro e he
    by_cases h : e ∈ K
    · have hi := Pairing.endpoints (W := K) (a := e.1) (b := e.2) (.inl h)
      simp [combine,r.small hi.1,r.small hi.2]
    exact hw e (List.mem_filter.mpr ⟨he,by simp [h]⟩)
  exact (w.spec.split_spec hk).2 t c ((w.combine_colors _ _).mp ⟨h0,full⟩) hs
    (fun _ => rfl) rfl

end Reserved

open SelectorBlock SelectorBlock.Ownership

def reservedAt (p : ℕ) := Tape.rename (Interval.shift p) reserved

theorem selector_reserved (w : Word) (p : ℕ)
    (hw : ∀ r ∈ reserved, (Interval.shift p r.1,Interval.shift p r.2) ∈ w.W)
    (h : ∀ c ∈ w.first :: w.cmds, c ∈ Tape.rename (Interval.shift p) localCommands ∨
       c.1 < p+30 ∨ p+35 < c.1) :
    w.Reserved (reservedAt p) := by
  have aux (r : Wire) (hr : r ∈ reserved) :
      p+30 ≤ Interval.shift p r.1 ∧ Interval.shift p r.1 ≤ p+35 ∧
      p+30 ≤ Interval.shift p r.2 ∧ Interval.shift p r.2 ≤ p+35 := by
    simp only [reserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [Interval.shift]
  constructor
  · intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact hw r hr
  · intro hz
    obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    have := aux r hr
    simp at hx; omega
  · intro c hc hm
    obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    have := aux r hr
    simp at hx
    rcases h c hc with ha|ha
    · have := local_keeps p ha hr
      omega
    · omega

theorem selector_open (w : Word) (p : ℕ)
    (hw : ∀ r ∈ reserved, (Interval.shift p r.1,Interval.shift p r.2) ∈ w.W)
    (h : ∀ c ∈ w.first :: w.cmds, c ∈ Tape.rename (Interval.shift p) localCommands ∨
       c.1 < p+30 ∨ p+35 < c.1)
    {k : ℕ} (hk : k < w.cmds.length) (f : Color ℕ) (q : Bool) :
    Respects (omitPairs (reservedAt p) (w.inner k))
      (Tape.crossed 0 (target w.cmds k) f q) ↔
    ∃ t, (t 0 = f 0 ∧ Respects (omitPairs (reservedAt p) w.localWires) (w.combine f t)) ∧
      Tape.Split w.cmds.length k q t :=
  (w.selector_reserved p hw h).split_open hk f q

end SmithOdd.Hub.Word
