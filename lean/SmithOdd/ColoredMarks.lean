import SmithOdd.ColoredBook

/-! Leaf/mark bijection for the concrete SMITH schedule. The coordinate
order is tag, unary clock, data wires in increasing order (wire 0 omitted).
The public assignment has only zeros after x, so the physical permutation
sending y to the very end is immaterial on a marked point. -/
namespace SmithOdd.ColoredBook
open Undirected Undirected.Book Pairing Pairing.Block Pairing.Net Pairing.Script
open ColoredCube
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable (M : Books) (z : Known) (C : Trace M)

def IsLeaf (u : Name) := u.length = z.val.1 ∧ oddAt z.val u = true

theorem public_layer : ((schedule M z).target.symm none).val = 2 := by
  let j : Fin (width M z + 1) := ⟨2, by have := width_ge M z; omega⟩
  have he : target M z j = none := by
    rw [target_none]
    have h := slot_drop M z j
    have hs : slot M z j = publicStep M z := (List.cons.inj h).1.symm
    rw [hs]; rfl
  exact congrArg Fin.val ((target M z).symm_apply_eq.mpr he.symm)

theorem coord_perm : (coords M z).Perm (window 0 (width M z)) := by
  refine (coords_perm M z).trans ?_
  rw [program_vars,width,Record.window_add,Nat.zero_add]
  exact List.perm_append_comm.trans ((List.reverse_perm _).append_right _)

theorem coord_len : (coords M z).length = width M z :=
  (coord_perm M z).length_eq.trans (length_window _ _)

theorem coord_mem {k : ℕ} : k ∈ coords M z ↔ 0 < k ∧ k ≤ width M z := by
  rw [(coord_perm M z).mem_iff,window_mem,Nat.zero_add]

theorem coord_start (i : ℕ) (hi : i < (coords M z).length)
    (ha : i < spanL M z + 1) : (coords M z)[i] = i + 1 := by
  simp only [coords] at hi ⊢
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp; omega)]
  by_cases hp : i < spanL M z
  · rw [List.getElem_append_left (by simpa using hp)]
    simp [window]; omega
  have he : i = spanL M z := by omega
  subst i
  rw [List.getElem_append_right (by simp)]
  simp [x]

theorem coord_stop (i : ℕ) (hi : i < (coords M z).length)
    (ha : spanL M z + 1 ≤ i) : spanL M z + 1 < (coords M z)[i] := by
  by_contra! hn
  have hp := ((coord_mem M z).mp (List.getElem_mem hi)).1
  let j := (coords M z)[i]-1
  have hj : j < (coords M z).length := by unfold j; omega
  have he : (coords M z)[j] = (coords M z)[i] := by
    rw [coord_start M z j hj (by unfold j; omega)]
    unfold j; omega
  have hi' := (coords_nodup M z).get_inj_iff.mp
    (show (coords M z).get ⟨j,hj⟩ = (coords M z).get ⟨i,hi⟩ from he)
  have hj' : j = i := congrArg Fin.val hi'
  unfold j at hj'; omega

def tape (M : Books) (z : Known) (C : Trace M) (u : Name) (i : Fin (width M z)) : Bool :=
  (Payload.word (C.code z) u).getD i.val false

theorem stores_iff_tape (d : Fin (width M z) → Bool) (u : Name) (hu : u.length = z.val.1) :
    Payload.Stores (coords M z) (fun k => !setting d k) (Payload.word (C.code z) u) ↔
      d = tape M z C u := by
  have hs (i : ℕ) (hi : i < (coords M z).length) :
      setting (tape M z C u) (coords M z)[i] = (Payload.word (C.code z) u).getD i false := by
    obtain ⟨hpos,hmax⟩ := (coord_mem M z).mp (List.getElem_mem hi)
    rw [setting,dite_eq_left (by omega),ite_eq_right (by omega),tape]
    by_cases ha : i < spanL M z + 1
    · simp [coord_start M z i hi ha]
    have hh := coord_stop M z i hi (by omega)
    have hl := C.word_length hu
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only; omega),List.getElem?_eq_none (by omega)]
  constructor
  · intro h
    funext i
    obtain ⟨k,hk,he⟩ := List.getElem_of_mem
      ((coord_mem M z).mpr (show 0 < i.val + 1 ∧ i.val+1 ≤ width M z from ⟨by omega,i.isLt⟩))
    have hp := (h k hk).trans (hs k hk).symm
    simpa only [he,Bool.not_not,setting_at] using hp
  rintro rfl i hi
  simp only [Bool.not_not,hs i hi]

theorem changed_iff (d : Fin (width M z) → Bool) :
    (¬ (P M z 2 d ↔ P M z 3 d)) ↔ ∃ u : Name, IsLeaf z u ∧ d = tape M z C u := by
  let v := setting d
  let b := fun k => !v k
  have ha : Aligned M z (coords M z) b v :=
    ⟨setting_zero d,by simp [b]⟩
  have hp := ha.physical C
  have he := hp.change (C.room rfl)
  rw [Pairing.Schedule.changed,hp.before,hp.after,← ha.before C,← ha.after C] at he
  have hj : After v (publicStep M z) ↔ P M z 3 d :=
    (rest_walk M z ha.zero).joins [] _ _ rfl
  rw [hj] at he
  refine he.trans (exists_congr fun u => ?_)
  change (u.length = z.val.1 ∧ oddAt z.val u = true ∧ _) ↔
     (u.length = z.val.1 ∧ oddAt z.val u = true) ∧ _
  rw [and_assoc]
  exact and_congr_right fun hu => and_congr_right fun _ => stores_iff_tape M z C d u hu

def encodePoint (M : Books) (z : Known) (C : Trace M) (u : Name) : Point (width M z) :=
  vertex 2 (tape M z C u)

theorem occurs_iff (w : Point (width M z)) :
    occurs (schedule M z) none w ↔ ∃ u : Name, IsLeaf z u ∧ w = encodePoint M z C u := by
  rw [mark_iff,public_layer]
  change w = vertex 2 (ColoredCube.data w) ∧
      (¬ (P M z 2 (ColoredCube.data w) ↔ P M z 3 (ColoredCube.data w))) ↔ _
  rw [changed_iff M z C]
  constructor
  · rintro ⟨hw,u,hu,h⟩
    exact ⟨u,hu,hw.trans (congrArg (vertex 2) h)⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨rfl,u,hu,rfl⟩


/-- Coordinates in the order tag, clock, data. -/
def serialize {b : ℕ} (w : Point b) : Name :=
  w none :: (List.ofFn (clock w) ++ List.ofFn (ColoredCube.data w))

theorem serialize_length {b : ℕ} (w : Point b) : (serialize w).length = b+b+1 := by
  simp [serialize]

theorem serialize_injective {b : ℕ} : Function.Injective (@serialize b) := by
  intro u v h
  obtain ⟨ht,he⟩ := List.cons.inj h
  have hl : (List.ofFn (clock u)).length = (List.ofFn (clock v)).length := by simp
  obtain ⟨hcl,hda⟩ := List.append_inj he hl
  funext i
  rcases i with _|⟨j|j⟩
  · exact ht
  · exact congrFun (List.ofFn_injective hcl) _
  exact congrFun (List.ofFn_injective hda) _

theorem get_pad (w : Name) (n i : ℕ) (hi : i < n) :
    (padBits n w)[i]'(by simpa using hi) = w.getD i false := by
  unfold padBits
  by_cases he : i < w.length
  · rw [List.getElem_append_left (by simp; omega),List.getElem_take,
      List.getD_eq_getElem _ _ he]
  rw [List.getElem_append_right (by simp; omega),List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega)]
  exact List.getElem_replicate _

/-- The entire public word, including the tag and the unary code of layer 2. -/
def encode (M : Books) (C : Trace M) (x : Known × Name) : Name :=
  true :: (padBits (width M x.1) [true,true] ++
    padBits (width M x.1) (Payload.word (C.code x.1) x.2))

/-- Read the first copy of the leaf name after the tag, clock and color. -/
def decode (M : Books) (x : Known × Name) : Name :=
  ((x.2.drop (1+width M x.1)).drop 1).take x.1.val.1

theorem encode_eq (u : Name) :
    encode M C (z,u) = serialize (encodePoint M z C u) := by
  change true :: (_ ++ _) = true :: (_ ++ _)
  refine congrArg (List.cons true) (congrArg₂ List.append ?_ ?_)
  · refine List.ext_getElem (by simp) ?_
    intro i h h'
    have hi : i < width M z := by simpa using h
    rw [get_pad _ _ i hi,List.getElem_ofFn]
    change [true,true].getD i false = decide (i < 2)
    match i with
    | 0 | 1 | _+2 => rfl
  refine List.ext_getElem (by simp) ?_
  intro i h h'
  have hi : i < width M z := by simpa using h
  rw [get_pad _ _ i hi,List.getElem_ofFn]
  rfl

theorem width_room : z.val.1 < width M z := by
  unfold width spanL Book.stop leftWidth Book.size
  omega

theorem decode_encode (u : Name) (hu : IsLeaf z u) :
    decode M (z,encode M C (z,u)) = u := by
  have hd (xs ys : Name) (h : xs.length = width M z) :
      (true :: (xs ++ ys)).drop (1+width M z) = ys := by
    rw [Nat.add_comm,List.drop_succ_cons,← h,List.drop_left]
  change (((true :: (_ ++ _)).drop (1+width M z)).drop 1).take z.val.1 = _
  rw [hd _ _ (length_padBits _ _)]
  have hn := width_room M z
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_take,List.length_drop,length_padBits,hu.1]; omega
  intro i h₁ h₂
  have hi : i < z.val.1 := hu.1 ▸ h₂
  rw [List.getElem_take,List.getElem_drop,get_pad _ (width M z) _ (by omega),Nat.add_comm 1 i]
  simp [Payload.word,Payload.key,List.getD_eq_getElem?_getD,List.getElem?_append_left h₂,h₂]

def decodePoint (w : Point (width M z)) : Name := decode M (z,serialize w)

theorem decode_encodePoint (u : Name) (hu : IsLeaf z u) :
    decodePoint M z (encodePoint M z C u) = u := by
  rw [decodePoint,← encode_eq,decode_encode M z C u hu]

theorem decoded (w : Point (width M z)) (hw : occurs (schedule M z) none w) :
    IsLeaf z (decodePoint M z w) ∧ encodePoint M z C (decodePoint M z w) = w := by
  obtain ⟨u,hu,rfl⟩ := (occurs_iff M z C w).mp hw
  rw [decode_encodePoint M z C u hu]
  exact ⟨hu,rfl⟩

theorem encoded (u : Name) (hu : IsLeaf z u) :
    occurs (schedule M z) none (encodePoint M z C u) ∧
      decodePoint M z (encodePoint M z C u) = u :=
  ⟨(occurs_iff M z C _).mpr ⟨u,hu,rfl⟩,decode_encodePoint M z C u hu⟩

def markEquiv (M : Books) (z : Known) (C : Trace M) :
    {u : Name // IsLeaf z u} ≃ {w : Point (width M z) // occurs (schedule M z) none w} where
  toFun u := ⟨encodePoint M z C u.val,(encoded M z C u.val u.property).1⟩
  invFun w := ⟨decodePoint M z w.val,(decoded M z C w.val w.property).1⟩
  left_inv u := Subtype.ext (decode_encodePoint M z C u.val u.property)
  right_inv w := Subtype.ext (decoded M z C w.val w.property).2

theorem width_poly : ComputableInPolyTime (width M) encKnown encUnary :=
  (spanL_poly M).unary_add' (spanR_poly M)

theorem encode_poly :
    ComputableInPolyTime (encode M C) (encProd encKnown encBits) encBits := by
  have hz := ComputableInPolyTime.fst encKnown encBits
  have hu := ComputableInPolyTime.snd encKnown encBits
  have hn := (width_poly M).comp hz
  have hk := bitsCons (.const false) (bitsAppend hu (bitsAppend hu (.const [false,false,false])))
  have hw := bitsAppend hk (bitsAppend (computableInPolyTime_evalCircuitOutputs (C.poly.comp hz) hk)
    (.const [true]))
  exact bitsCons (.const true) (bitsAppend (computableInPolyTime_padBits hn (.const [true,true]))
    (computableInPolyTime_padBits hn hw))

theorem decode_poly :
    ComputableInPolyTime (decode M) (encProd encKnown encBits) encBits := by
  have hz := ComputableInPolyTime.fst encKnown encBits
  have hn := (ComputableInPolyTime.const 1).unary_add' ((width_poly M).comp hz)
  have hd := bitsDropWithInput (ComputableInPolyTime.snd encKnown encBits) hn
  exact bitsTakeWithInput (bitsDropWithInput hd (.const 1)) (Payload.width_poly.comp hz)

/-- Only words of the right length can be marked. -/
def MarkedBits (bs : Name) : Prop :=
  ∃ w : Point (width M z), occurs (schedule M z) none w ∧ serialize w = bs

theorem encodedBits (u : Name) (hu : IsLeaf z u) :
    MarkedBits M z (encode M C (z,u)) ∧ decode M (z,encode M C (z,u)) = u :=
  ⟨⟨encodePoint M z C u,(encoded M z C u hu).1,(encode_eq M z C u).symm⟩,
    decode_encode M z C u hu⟩

theorem decodedBits (bs : Name) (h : MarkedBits M z bs) :
    IsLeaf z (decode M (z,bs)) ∧ encode M C (z,decode M (z,bs)) = bs := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨hu,he⟩ := decoded M z C w hw
  exact ⟨hu,(encode_eq M z C _).trans (congrArg serialize he)⟩

theorem distinguished :
    MarkedBits M z (encode M C (z,zeroVertex z.val.1)) :=
  (encodedBits M z C _ ⟨length_zeroVertex _,z.property⟩).1

theorem other_mark_iff (bs : Name) (h : MarkedBits M z bs) :
    Other z (decode M (z,bs)) ↔ bs ≠ encode M C (z,zeroVertex z.val.1) := by
  obtain ⟨hu,he⟩ := decodedBits M z C bs h
  rw [other_iff]
  refine ⟨fun ⟨_,_,hne⟩ heq => ?_, fun hne => ⟨hu.1,hu.2,fun heq => ?_⟩⟩
  · rw [heq] at hne
    exact hne (decode_encode M z C _ ⟨length_zeroVertex _,z.property⟩)
  rw [heq] at he
  exact hne he.symm

/-- The uniform clock construction, stated on the normalized Frontier LEAF domain. -/
structure Correspondence (M : Books) (C : Trace M) : Prop where
  width_time : ComputableInPolyTime (width M) encKnown encUnary
  encode_time : ComputableInPolyTime (encode M C) (encProd encKnown encBits) encBits
  decode_time : ComputableInPolyTime (decode M) (encProd encKnown encBits) encBits
  dimension : ∀ z, 2 ≤ width M z + width M z + 1
  origin : ∀ z e, ¬ occurs (schedule M z) e (fun _ => false)
  independent : ∀ z i w v, (∀ j, j ≠ i → w j = v j) →
    (occurs (schedule M z) (some i) w ↔ occurs (schedule M z) (some i) v)
  events : ∀ z w, (∀ e, ¬ occurs (schedule M z) e w) ∨
    (∃ a b, a ≠ b ∧ color a ≠ color b ∧ ∀ e, occurs (schedule M z) e w ↔ (e = a ∨ e = b))
  encode_point : ∀ z u, IsLeaf z u → occurs (schedule M z) none (encodePoint M z C u) ∧
    decodePoint M z (encodePoint M z C u) = u
  decode_point : ∀ z w, occurs (schedule M z) none w → IsLeaf z (decodePoint M z w) ∧
    encodePoint M z C (decodePoint M z w) = w
  encode_bits : ∀ z u, IsLeaf z u → MarkedBits M z (encode M C (z,u)) ∧
    decode M (z,encode M C (z,u)) = u
  decode_bits : ∀ z bs, MarkedBits M z bs → IsLeaf z (decode M (z,bs)) ∧
    encode M C (z,decode M (z,bs)) = bs

theorem checked : Correspondence M C where
  width_time := width_poly M
  encode_time := encode_poly M C
  decode_time := decode_poly M
  dimension z := by have := width_ge M z; omega
  origin z := ColoredCube.origin (schedule M z)
  independent z i _ _ := ColoredCube.independent (schedule M z) i
  events z := zero_or_two (schedule M z)
  encode_point z := encoded M z C
  decode_point z := decoded M z C
  encode_bits z := encodedBits M z C
  decode_bits z := decodedBits M z C

theorem colored_cube_correspondence : ∃ (M : Books) (C : Trace M), Correspondence M C := by
  obtain ⟨M⟩ := Book.uniform
  obtain ⟨C⟩ := Book.trace_uniform M
  exact ⟨M,C,checked M C⟩

end SmithOdd.ColoredBook
