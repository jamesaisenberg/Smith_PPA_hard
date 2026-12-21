module

public import ReturnWindow

@[expose] public section

/-! Orient the six-contact bundles in increasing order of physical
addresses. Idle program edges are the same in either direction. -/
namespace SmithOdd.Short.Geometry
open Hub Network Undirected Pairing Steps Visits Short.Tape

def One (i : ℕ) (h : Color ℕ) (s : Read) (a b : Bool) :=
  if s.2.1 = i then
    a = h s.1 ∧ h (s.1+1) = h (s.1+2) ∧ h (s.1+3) = h (s.1+4) ∧ b = h (s.1+5)
  else a = b

inductive Trail (i : ℕ) (h : Color ℕ) : List Read → Bool → Bool → Prop
  | nil (a) : Trail i h [] a a
  | cons {a b c : Bool} {s : Read} {A : List Read} :
      One i h s a b → Trail i h A b c → Trail i h (s::A) a c

variable {i x : ℕ} {h : Color ℕ} {a b c : Bool} {s : Read} {A B : List Read}
theorem Trail.split (ht : Trail i h (A++B) a b) :
    ∃ c, Trail i h A a c ∧ Trail i h B c b := by
  induction A generalizing a with
  | nil => exact ⟨a,.nil _,ht⟩
  | cons s A ih =>
    rw [List.cons_append] at ht
    cases ht with
    | cons he ht =>
      obtain ⟨c,hc,hb⟩ := ih ht
      exact ⟨c,.cons he hc,hb⟩

theorem matches6 (a b : Bool) (k : ℕ) (r n : Bool) (h : Color ℕ)
    (ht : Flow a ((six k r n).map h) b) :
    (if r then a else b) = h k ∧ h (k+1) = h (k+2) ∧ h (k+3) = h (k+4) ∧
    (if r then b else a) = h (k+5) := by
  have inv {u t y p q z : Bool} (h : Flow a [u,t,y,p,q,z] b) :
      b = u ∧ t = y ∧ p = q ∧ a = z := by
    generalize he : [u,t,y,p,q,z] = L at h
    cases h with
    | nil => cases he
    | step d e f hh =>
      simp only [List.cons.injEq] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,he⟩ := he
      subst_vars
      cases hh
      exact ⟨rfl,rfl,rfl,rfl⟩
  cases r <;> cases n <;> simp [six] at ht ⊢ <;> have := inv ht <;> grind

def stream (x : ℕ) (h : Color ℕ) (A : List Read) := (cables x A).map h
theorem stream_app : stream x h (A++B) = stream x h A ++ stream x h B := by
  rw [stream,cables,List.flatMap_append,List.map_append]; rfl

theorem stream_len : (stream x h A).length = 6*A.length := by
  rw [stream,List.length_map,len_cables]

theorem forward (hr : ∀ s ∈ A, x < s.1)
    (ht : Flow a (stream x h (select A i)) b) : Trail i h A a b := by
  induction A generalizing a with
  | nil => cases ht; exact .nil _
  | cons s A ih =>
    have hu := fun t ht => hr t (List.mem_cons_of_mem _ ht)
    by_cases hi : s.2.1 = i
    · have he : select (s::A) i = [s] ++ select A i := by simp [select,hi]
      rw [he,stream_app] at ht
      obtain ⟨c,hc,hb⟩ := ht.split stream_len
      rw [stream,cables,List.flatMap_singleton,order6] at hc
      refine .cons ?_ (ih hu hb)
      simpa [One,hi,hr _ List.mem_cons_self] using matches6 _ _ _ _ _ _ hc
    · rw [show select (s::A) i = select A i by simp [select,hi]] at ht
      exact .cons (by simp [One,hi]) (ih hu ht)

theorem backward (hr : ∀ s ∈ A, s.1 < x)
    (ht : Flow a (stream x h (select A i).reverse) b) : Trail i h A b a := by
  induction A generalizing b with
  | nil => cases ht; exact .nil _
  | cons s A ih =>
    have hu := fun t ht => hr t (List.mem_cons_of_mem _ ht)
    by_cases hi : s.2.1 = i
    · have he : (select (s::A) i).reverse = (select A i).reverse ++ [s] := by simp [select,hi]
      rw [he,stream_app] at ht
      obtain ⟨c,hc,hb⟩ := ht.split stream_len
      rw [stream,cables,List.flatMap_singleton,order6] at hb
      refine .cons ?_ (ih hu hc)
      simpa [One,hi,not_lt_of_ge (hr _ List.mem_cons_self).le] using matches6 _ _ _ _ _ _ hb
    · rw [show select (s::A) i = select A i by simp [select,hi]] at ht
      exact .cons (by simp [One,hi]) (ih hu ht)

theorem prescribe {K : List ℕ} {A : List Bool} (hn : K.Nodup) (hl : K.length = A.length) :
    ∃ h : Color ℕ, K.map h = A := by
  induction K generalizing A with
  | nil => cases A <;> simp_all
  | cons k K ih =>
    cases A with
    | nil => simp at hl
    | cons a A =>
      obtain ⟨hk,hn⟩ := List.nodup_cons.mp hn
      obtain ⟨h,rfl⟩ := ih hn (by simpa using hl)
      refine ⟨Function.update h k a,?_⟩
      rw [List.map_cons,Function.update_self]
      congr 1
      exact List.map_eq_map_iff.mpr fun j hj => Function.update_of_ne
        (show j ≠ k from fun e => hk (e ▸ hj)) _ _

theorem prescribe_stream (M : Networks) (z : Known) (hi : i ∈ ids M z) (w : Color ℕ) :
    ∃ h, stream (offset M z i) h (others M z i) = send w 32 (6*(others M z i).length) := by
  apply prescribe
  · have hn := (ranges M z).nodup_iff.mpr List.nodup_range
    have hc := (List.nodup_flatMap.mp hn.of_append_right).1 i hi
    have hm := ((ordered M z hi).flatMap_right group).nodup_iff.mpr hc
    rw [List.flatMap_cons] at hm
    exact (cable_bag ..).nodup_iff.mpr hm.of_append_right
  · rw [len_cables,send,List.length_map,List.length_range']

end SmithOdd.Short.Geometry
