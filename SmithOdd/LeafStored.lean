module

public import SmithOdd.LeafTrace

@[expose] public section

/-! Order the logical variables with y last, independently of their
marker positions in the physical program. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

open Payload
variable (M : Books) (z : Known)

def coords := (window 0 (spanL M z) ++ [x M z]) ++ names (copyR M z) ++ [y M z]

theorem coords_perm : (coords M z).Perm (vars (program M z)) := by
  rw [program_vars,← totalR,coords,List.append_assoc,List.append_assoc]
  refine List.perm_append_comm.trans (List.Perm.append ?_ (List.reverse_perm _).symm)
  apply List.Perm.cons
  simp

theorem coords_nodup : (coords M z).Nodup :=
  (coords_perm M z).symm.nodup (unique M z)

theorem coords_len :
    (coords M z).length = spanL M z + 1 + (names (copyR M z)).length + 1 := by
  simp [coords]; omega

variable {M z} {ids : List ℕ} {b : ℕ → Bool} {v : Setting} {l : Left z.val}

theorem padded_entry (s : Name) (n : ℕ) (w : Bool) (i : ℕ)
    (hi : i < (s ++ zeroVertex n ++ [w]).length) :
    (s ++ zeroVertex n ++ [w])[i] = if i+1 = s.length+n+1 then w else s.getD i false := by
  have he : (s ++ zeroVertex n).length = s.length+n := by simp
  have hh : i < s.length+n+1 := by simp at hi; omega
  split
  · exact List.getElem_concat_length (by omega) hi
  rw [List.getElem_append_left (show i < (s ++ zeroVertex n).length by omega),
    List.getD_eq_getElem?_getD]
  by_cases h : i < s.length
  · rw [List.getElem_append_left h,List.getElem?_eq_getElem h]; rfl
  rw [List.getElem_append_right (by omega : s.length ≤ i),List.getElem?_eq_none (by omega)]
  exact List.getElem_replicate _

theorem record_iff {a : Input} {e : Undirected.Event a} {c : CircuitCode} {n : ℕ}
    (h : ids.length = (fields c e).length+n+1) :
    Payload.Record ids c b e ↔
      ids.map (fun i => !b i) = fields c e ++ zeroVertex n ++ [e.y] := by
  rw [Payload.Record,and_iff_right (by omega)]
  constructor
  · intro hh
    refine List.ext_getElem (by simp [h,Nat.add_assoc]) ?_
    intro i hi hj
    rw [List.getElem_map,padded_entry,hh _ (by simpa using hi),h]
  intro he i hi
  have hh : i < (ids.map fun k => !b k).length := by simpa using hi
  have he' := List.getElem_of_eq he hh
  rw [List.getElem_map,padded_entry] at he'
  rw [h]
  exact he'

structure Aligned (M : Books) (z : Known) (ids : List ℕ) (b : ℕ → Bool) (v : Setting) : Prop where
  zero : v 0 = false
  bits : ids.map (fun i => !b i) = (coords M z).map v

theorem Aligned.length (h : Aligned M z ids b v) : ids.length = (coords M z).length := by
  simpa using congrArg List.length h.bits

theorem Trace.room (C : Trace M) (h : ids.length = (coords M z).length)
    (u : Name) (hu : u.length = z.val.1) : (word (C.code z) u).length < ids.length := by
  rw [h,coords_len,C.word_length hu]; omega

theorem Aligned.record (h : Aligned M z ids b v) (C : Trace M)
    (e : Undirected.Event z.val) (hl : e.l.ok) :
    Payload.Record ids (C.code z) b e ↔
      LS M z v e.l ∧ v (x M z) = e.x ∧ v (y M z) = e.y ∧ Pass v (zeros (copyR M z)) := by
  rcases e with ⟨l,u,w⟩
  have he := C.fields_eq l hl u w
  have hn : ids.length = (fields (C.code z) ⟨l,u,w⟩).length + (names (copyR M z)).length + 1 := by
    rw [he,h.length,coords_len,List.length_append,left_len M hl]; rfl
  rw [record_iff hn,h.bits,he,pass_zeros,← List.map_eq_replicate_iff]
  simp only [coords,List.map_append,List.map_singleton,LS,Net.bits,zeroVertex]
  have h1 : ((window 0 (spanL M z)).map v).length = (leftTape M z l).length := by
    simp [left_len M hl]
  constructor
  · intro ha
    obtain ⟨hb,hc⟩ := List.append_inj ha (by simp [left_len M hl])
    obtain ⟨hd,hf⟩ := List.append_inj hb (by simp [left_len M hl])
    obtain ⟨hg,hh⟩ := List.append_inj hd h1
    exact ⟨hg,(List.cons.inj hh).1,(List.cons.inj hc).1,hf⟩
  rintro ⟨h1,h2,h3,h4⟩
  rw [h1,h2,h3,h4]

theorem Aligned.before (h : Aligned M z ids b v) (C : Trace M) :
    Before v (publicStep M z) ↔ ∃ e : Undirected.Event z.val,
      Payload.Record ids (C.code z) b e ∧ prior e := by
  rw [public_before,selected_iff M z h.zero]
  constructor
  · rintro ⟨⟨l,hs,hp⟩,hz⟩
    exact ⟨seen M z v l,(h.record C _ hp.1).mpr ⟨hs,rfl,rfl,hz⟩,hp⟩
  rintro ⟨⟨l,u,w⟩,hr,hp⟩
  obtain ⟨hs,rfl,rfl,hz⟩ := (h.record C _ hp.1).mp hr
  exact ⟨⟨l,hs,hp⟩,hz⟩

theorem Aligned.after (h : Aligned M z ids b v) (C : Trace M) :
    After v (publicStep M z) ↔ ∃ e : Undirected.Event z.val,
      Payload.Record ids (C.code z) b e ∧ prior e ∧ Undirected.clause e = true := by
  rw [public_after,approved_iff M z h.zero]
  constructor
  · rintro ⟨⟨l,hl,hs,hp⟩,hz⟩
    exact ⟨seen M z v l,(h.record C _ hl).mpr ⟨hs,rfl,rfl,hz⟩,hp⟩
  rintro ⟨⟨l,u,w⟩,hr,hp,hc⟩
  obtain ⟨hs,rfl,rfl,hz⟩ := (h.record C _ hp.1).mp hr
  exact ⟨⟨l,hp.1,hs,hp,hc⟩,hz⟩

theorem Aligned.boundaries (h : Aligned M z ids b v) (C : Trace M)
    {F : Judge} {W : Table} {q : Pairing.Schedule.Event}
    (ho : listPass F W (old q) ↔ Before v (publicStep M z))
    (hn : listPass F W (new q) ↔ After v (publicStep M z)) :
    Boundaries z.val ids (C.code z) b F W q :=
  ⟨ho.trans (h.before C),hn.trans (h.after C)⟩

end SmithOdd.Undirected.Book
