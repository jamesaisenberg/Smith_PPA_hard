module

public import SmithOdd.LeafTape

@[expose] public section

/-! Copy the selected column of the incidence table, then fill the
unique circuit trace on the destination. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def la := ((DL M z).2.drop 4).take (size z.val)
def lb := (((DL M z).2.drop 4).drop (size z.val)).take (size z.val)
def lc := (((DL M z).2.drop 4).drop (size z.val)).drop (size z.val)
def ra := ((DR M z).2.drop 1).take (size z.val)
def rb := ((DR M z).2.drop 1).drop (size z.val)

def thirdGate : Gate := (spanL M z + 3,(x M z,true),(y M z,true))
def copyR : List Gate :=
  let n := size z.val
  let o := spanL M z + 3
  [thirdGate M z] ++
    field o n o true (la M z) ++
    field (o+n) n (x M z) true (lb M z) ++
    field (o+n+n) n (y M z) true (lc M z) ++ RG M z

def copyL : List Gate :=
  let n := size z.val
  field 1 n 1 false (ra M z) ++
    field (1+n) n 1 true (rb M z) ++ LG M z

variable {M : Books} {z : Known} {v : Setting} {l : Left z.val} {r : Right z.val}

theorem LS.rows (hs : LS M z v l) (hv : v 0 = false) (hl : l.ok) :
    (la M z).map (Block.read v) = fit z.val (forward z.val (L l) false false) ∧
    (lb M z).map (Block.read v) = fit z.val (forward z.val (L l) true false) ∧
    (lc M z).map (Block.read v) = fit z.val (forward z.val (L l) false true) := by
  obtain ⟨hu,hg⟩ := (LS_iff hv hl).mp hs
  have ho := outputL hv ((holds_append ..).mp hg).1
  rw [hu,leftOut] at ho
  simp only [la,lb,lc,List.map_take,List.map_drop,ho,List.drop_succ_cons,List.drop_zero,
    List.take_left' (fit_length _ _),List.drop_left' (fit_length _ _),and_self]

theorem RS.rows (hs : RS M z v r) (hv : v 0 = false) :
    (ra M z).map (Block.read v) = leftName (r.read false) ∧
    (rb M z).map (Block.read v) = leftName (r.read true) := by
  obtain ⟨hu,hg⟩ := (RS_iff hv).mp hs
  have ho := outputR hv hg
  rw [hu,rightOut] at ho
  simp only [ra,rb,List.map_take,List.map_drop,ho,List.drop_succ_cons,List.drop_zero,
    List.take_left' (left_size (read_ok _ _)),List.drop_left' (left_size (read_ok _ _)),
    back_table,fit_eq (left_size (read_ok _ _)),and_self]

theorem split_bits (v : Setting) (o n k : ℕ) (a b : Name) (h : a.length = n) :
    bits v o (n+k) = a ++ b ↔ bits v o n = a ∧ bits v (o+n) k = b := by
  rw [bits_add]
  exact ⟨fun he => List.append_inj he ((length_bits ..).trans h.symm),
    fun ⟨e,f⟩ => by rw [e,f]⟩

theorem slot_length {a : Input} (c : Bool) {u : Name} (hu : u.length = size a) :
    (slot a c u).length = size a := by cases c <;> simp [slot,hu]

theorem RS.copy (hs : RS M z v r) (hv : v 0 = false) (hi : Inc l r) (hc : v 1 = l.color) :
    Holds v (copyL M z) ↔ LS M z v l := by
  obtain ⟨ha,hb⟩ := hs.rows hv
  have hl : l.ok := hi ▸ read_ok r l.color
  simp only [copyL,holds_append,holds_field (ha ▸ left_size (read_ok r false) :
    ((ra M z).map (Block.read v)).length = size z.val),holds_field (hb ▸ left_size (read_ok r true) :
    ((rb M z).map (Block.read v)).length = size z.val),ha,hb,hc,LS_iff hv hl]
  rw [leftWidth,Nat.add_assoc,bits_cons,L,leftForm,List.cons.injEq,hc,
    split_bits _ _ _ _ _ _ (slot_length _ (left_size hl))]
  unfold Inc at hi
  cases he : l.color <;> rw [he] at hi <;> simp [slot,hi]

theorem third_eq :
    Holds v [thirdGate M z] ↔ v (spanL M z+3) = third (v (x M z)) (v (y M z)) := by
  simp [Holds,thirdGate,third,Block.read]

theorem LS.copy (hs : LS M z v l) (hv : v 0 = false) (hl : l.ok) (hi : Inc l r)
    (hc : (v (x M z),v (y M z)) = r.color) :
    Holds v (copyR M z) ↔ RS M z v r := by
  obtain ⟨ha,hb,hd⟩ := hs.rows hv hl
  simp only [copyR,holds_append,third_eq,holds_field (congrArg List.length ha |>.trans (fit_length _ _)),
    holds_field (congrArg List.length hb |>.trans (fit_length _ _)),
    holds_field (congrArg List.length hd |>.trans (fit_length _ _)),ha,hb,hd,RS_iff hv]
  rw [rightWidth,show 3 + size z.val + size z.val + size z.val =
    1+(1+(1+(size z.val+(size z.val+size z.val)))) by omega,
    bits_cons,bits_cons,bits_cons,R,rightForm,List.cons.injEq,List.cons.injEq,List.cons.injEq,
    split_bits _ _ _ _ _ _ (slot_length _ (right_size r)),
    split_bits _ _ _ _ _ _ (slot_length _ (right_size r))]
  have hx : v (x M z) = r.color.1 := congrArg Prod.fst hc
  have hy : v (y M z) = r.color.2 := congrArg Prod.snd hc
  have hr := color_ok r
  have hf := forward_table hi
  generalize r.color = p at *
  rcases p with ⟨u,w⟩
  cases u <;> cases w <;> simp [third] at hx hy hr hf ⊢
  all_goals
    simp only [x,y] at hx hy ⊢
    simp [hx,hy,slot,hf,fit_eq (right_size r)]
    grind

/-- The common boundary of the forward and reversed halves. -/
def middle (M : Books) (z : Known) (v : Setting) :=
  ∃ l r, LS M z v l ∧ RS M z v r ∧ Inc l r

theorem forward_middle (M : Books) (z : Known) (hv : v 0 = false) :
    ((∃ l, l.ok ∧ LS M z v l ∧ passes l (v (x M z),v (y M z))) ∧ Holds v (copyR M z)) ↔
      middle M z v := by
  constructor
  · rintro ⟨⟨l,hl,hs,hp⟩,hg⟩
    obtain ⟨r,hi,hc⟩ := (left_exists ..).mpr hp
    exact ⟨l,r,hs,(hs.copy hv hl hi hc.symm).mp hg,hi⟩
  rintro ⟨l,r,hs,ht,hi⟩
  have hl : l.ok := hi ▸ read_ok r l.color
  exact ⟨⟨l,hl,hs,(left_exists ..).mp ⟨r,hi,ht.color.symm⟩⟩,
    (hs.copy hv hl hi ht.color).mpr ht⟩

theorem backward_middle (M : Books) (z : Known) (hv : v 0 = false) :
    Pass v (RC M z) ∧ Holds v (copyL M z) ↔ middle M z v := by
  rw [RC_iff M z hv]
  constructor
  · rintro ⟨⟨r,hs⟩,hg⟩
    obtain ⟨hi,hc⟩ := (right_inc r (v 1) _).mp rfl
    exact ⟨_,r,(hs.copy hv hi hc.symm).mp hg,hs,hi⟩
  rintro ⟨l,r,hs,ht,hi⟩
  exact ⟨⟨r,ht⟩,(ht.copy hv hi hs.color).mpr hs⟩

end SmithOdd.Undirected.Book
