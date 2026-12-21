module

public import SmithOdd.RecordFunction

@[expose] public section

/-! A field of the destination name is the conjunction of a destination
color literal and a vector of outputs from the source circuit. -/
namespace SmithOdd.Pairing.Record
open Block Schedule Net Source Cslib.Complexity

theorem window_add (o n m : ℕ) : window o (n+m) = window o n ++ window (o+n) m := by
  unfold window
  rw [show o+n+1 = o+1+n by omega,List.range'_append_1]

theorem bits_add (v : Setting) (o n m : ℕ) :
    bits v o (n+m) = bits v o n ++ bits v (o+n) m := by
  simp only [bits,window_add,List.map_append]

theorem bits_cons (v : Setting) (o n : ℕ) : bits v o (1+n) = v (o+1) :: bits v (o+1) n := by
  rw [bits_add]; rfl

theorem bits_equal {v w : Setting} {o n : ℕ} :
    bits v o n = bits w o n ↔ ∀ x ∈ window o n, v x = w x := List.map_inj_left

theorem bits_zero {v : Setting} {o n : ℕ} :
    bits v o n = zeroVertex n ↔ ∀ x ∈ window o n, v x = false := by
  simpa [bits,zeroVertex] using (List.map_eq_replicate_iff (l := window o n) (f := v) (b := false))

def field (o n b : ℕ) (h : Bool) (L : List Lit) : List Gate :=
  (List.range n).map fun i => (o+1+i,(b,!h),L.getD i Script.cold)

def Within (B : ℕ → Prop) (L : List Lit) := ∀ l ∈ L, B l.1

variable {o n b : ℕ} {v : Setting} {B : ℕ → Prop} {h : Bool} {L : List Lit}

theorem Within.get (hL : Within B L) (hz : B 0) (i : ℕ) : B (L.getD i Script.cold).1 := by
  by_cases hi : i < L.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact hL _ (List.getElem_mem hi)
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : L.length ≤ i),Script.cold] using hz

theorem Within.mono {E : ℕ → Prop} (hL : Within B L) (f : ∀ x, B x → E x) : Within E L :=
  fun l hl => f _ (hL l hl)

theorem names_field (o n b : ℕ) (h : Bool) (L : List Lit) :
    names (field o n b h L) = window o n := by
  simp [field,names,window,List.range'_eq_map_range,Function.comp_def]

theorem ordered_field (hz : B 0) (hb : B b) (hL : Within B L) : Ordered B (field o n b h L) := by
  intro P g R he
  have hm : g ∈ field o n b h L := he.symm ▸ List.mem_append_cons_self
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact ⟨.inl hb,.inl (hL.get hz i)⟩

theorem holds_field (hl : (L.map (Block.read v)).length = n) :
    Holds v (field o n b h L) ↔
      bits v o n = (if v b = h then L.map (Block.read v) else zeroVertex n) := by
  have hd : (v b ^^ (!h)) = decide (v b = h) := by cases v b <;> cases h <;> decide
  have he : Holds v (field o n b h L) ↔
      bits v o n = (List.range n).map (fun i => Block.read v (b,!h) && Block.read v (L.getD i Script.cold)) := by
    simp only [Holds,field,List.forall_mem_map,bits,window,List.range'_eq_map_range,List.map_map,
      Function.comp_def,List.map_inj_left]
  rw [he]
  have e : Block.read v (b,!h) = decide (v b = h) := hd
  rw [e]
  have le : L.length = n := by simpa using hl
  split_ifs with h'
  · simp only [h',decide_true,Bool.true_and]
    have lm : (List.range n).map (fun i => Block.read v (L.getD i Script.cold)) =
        L.map (Block.read v) := by
      apply List.ext_getElem (by simp [le])
      intro i hi hj
      have hi' : i < L.length := by simpa using hj
      simp [List.getD_eq_getElem?_getD,hi']
    rw [lm]
  · simp [h',zeroVertex]

theorem holds_append (v : Setting) (G H : List Gate) :
    Holds v (G ++ H) ↔ Holds v G ∧ Holds v H := by
  simp only [Holds,List.forall_mem_append]

theorem names_append (G H : List Gate) : names (G ++ H) = names G ++ names H :=
  List.map_append

end SmithOdd.Pairing.Record
