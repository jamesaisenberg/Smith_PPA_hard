module

public import ShortUniform
public import SmithOdd.LeafCopy
public import SmithSelector

@[expose] public section

/-! Concrete gate lists. Uses the generic field and network lemmas from SmithOdd,
but the new control list has *two* controls and the fields use names of length 2n. -/
namespace SmithOdd.Short.Tape
open Cslib.Complexity Undirected Pairing Pairing.Schedule Pairing.Block Pairing.Net
open Pairing.Record (bits_add bits_cons bits_equal bits_zero holds_append field holds_field)
open Undirected.Book (port read_port split_bits)
variable (M : Networks) (z : Known)

def stop := 0 + leftSize z.val + M.left.k z
def A := stop M z + 1
def T := stop M z + 2
def x := T M z + 1
def y := T M z + 2
def spanR := rightSize z.val + M.right.k z
def DL := M.left.D z 0
def DR := M.right.D z (T M z)
def stamp : List Gate :=
  [(A M z,port (DL M z) 1,port (DL M z) 1),
   (T M z,port (DL M z) 2,port (DL M z) 2)]
def LG := (DL M z).1 ++ stamp M z
def RG := (DR M z).1
def la := ((DL M z).2.drop 4).take (width z.val)
def lb := (((DL M z).2.drop 4).drop (width z.val)).take (width z.val)
def lc := (((DL M z).2.drop 4).drop (width z.val)).drop (width z.val)
def ra := ((DR M z).2.drop 1).take (width z.val)
def rb := ((DR M z).2.drop 1).drop (width z.val)
def thirdGate : Gate := (T M z + 3,(x M z,true),(y M z,true))
def F0 : List Gate :=
  let n := width z.val
  let o := T M z + 3
  [thirdGate M z] ++
    field o n o true (la M z) ++
    field (o+n) n (x M z) true (lb M z) ++
    field (o+n+n) n (y M z) true (lc M z)
def G0 : List Gate :=
  let n := width z.val
  field 1 n 1 false (ra M z) ++ field (1+n) n 1 true (rb M z)
def F := F0 M z ++ RG M z
def G := G0 M z ++ LG M z
def rawL (v : Setting) := bits v 0 (leftSize z.val)
def rawR (v : Setting) := bits v (T M z) (rightSize z.val)
def LV := port (DL M z) 0
def RV := port (DR M z) 0
def D := port (DL M z) 3
def active (v : Setting) : Bool :=
  SelectorBlock.new (v (A M z)) (v (T M z)) (v (x M z)) (v (y M z))
def survives (v : Setting) := !(Block.read v (D M z) && v (x M z))

variable {M z} {v : Setting}

theorem outputL (hv : v 0 = false) (hg : Holds v (DL M z).1) :
    (DL M z).2.map (Block.read v) = leftOut z.val (rawL z v) :=
  (M.left.realizes z).output 0 v hv hg

theorem outputR (hv : v 0 = false) (hg : Holds v (RG M z)) :
    (DR M z).2.map (Block.read v) = rightOut z.val (rawR M z v) :=
  (M.right.realizes z).output _ v hv hg

theorem controls (hv : v 0 = false) (hg : Holds v (LG M z)) :
    v (A M z) = flagA z.val (rawL z v) ∧ v (T M z) = flagT z.val (rawL z v) ∧
    Block.read v (D M z) = flagD z.val (rawL z v) ∧
    Block.read v (LV M z) = checkL z.val (rawL z v) := by
  obtain ⟨hd,hs⟩ := (holds_append ..).mp hg
  have ho := outputL hv hd
  simp only [Holds,stamp,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    read_port hv,ho,Bool.and_self] at hs
  rw [D,LV,read_port hv,read_port hv,ho]
  exact ⟨hs.1,hs.2.1,rfl,rfl⟩

theorem colors (v : Setting) (M : Networks) (z : Known) :
    getC (rawL z v) = v 1 ∧ getX (rawR M z v) = v (x M z) ∧
    getY (rawR M z v) = v (y M z) := by
  simp only [rawL,rawR,leftSize,rightSize,show 1 + width z.val + width z.val =
      1 + (width z.val + width z.val) by omega,
    show 3 + width z.val + width z.val + width z.val =
      1 + (1 + (1 + (width z.val + (width z.val + width z.val)))) by omega,bits_cons]
  exact ⟨rfl,rfl,rfl⟩

theorem left_rows (hv : v 0 = false) (hg : Holds v (LG M z)) :
    (la M z).map (Block.read v) = outL z.val (rawL z v) false false ∧
    (lb M z).map (Block.read v) = outL z.val (rawL z v) true false ∧
    (lc M z).map (Block.read v) = outL z.val (rawL z v) false true := by
  have ho := outputL hv ((holds_append ..).mp hg).1
  simp only [la,lb,lc,List.map_take,List.map_drop,ho,leftOut,outL,List.drop_succ_cons,List.drop_zero,
    List.take_left' (fit_length _ _),List.drop_left' (fit_length _ _),and_self]

theorem right_rows (hv : v 0 = false) (hg : Holds v (RG M z)) :
    (ra M z).map (Block.read v) = outR z.val (rawR M z v) false ∧
    (rb M z).map (Block.read v) = outR z.val (rawR M z v) true := by
  have ho := outputR hv hg
  simp only [ra,rb,List.map_take,List.map_drop,ho,rightOut,outR,List.drop_succ_cons,List.drop_zero,
    List.take_left' (fit_length _ _),List.drop_left' (fit_length _ _),and_self]

theorem copyL (hv : v 0 = false) (hg : Holds v (RG M z))
    (hgood : checkR z.val (rawR M z v) = true) :
    Holds v (G0 M z) ↔ rawL z v = backward z.val (rawR M z v) (getC (rawL z v)) := by
  have hh (c : Bool) : outR z.val (rawR M z v) c =
      joint (readR (getR z.val (rawR M z v)) c).2 :=
    fit_eq (joint_size (l_width (readR_valid (Bool.and_eq_true_iff.mp hgood).1 c)))
  obtain ⟨ha,hb⟩ := right_rows hv hg
  rw [hh] at ha hb
  have hh' (c : Bool) := joint_size (l_width (readR_valid
    (show validR z.val (getR z.val (rawR M z v)) = true from (Bool.and_eq_true_iff.mp hgood).1) c))
  rw [G0,holds_append,holds_field ((congrArg List.length ha).trans (hh' false)),
    holds_field ((congrArg List.length hb).trans (hh' true)),ha,hb,(colors v M z).1]
  rw [rawL,leftSize,Nat.add_assoc,bits_cons,backward,List.cons.injEq]
  cases v 1 <;> simp [mask,split_bits _ _ _ _ _ _ (mask_size _),
    split_bits _ _ _ _ _ _ (hh' false)]

theorem third_eq :
    Holds v [thirdGate M z] ↔ v (T M z+3) = third (v (x M z)) (v (y M z)) := by
  simp [Holds,thirdGate,third,Block.read]

def gated (a : Input) (s : Name) (u w : Bool) :=
  let b := third u w
  u :: w :: b :: (mask a b (outL a s false false) ++
    (mask a u (outL a s true false) ++ mask a w (outL a s false true)))

theorem outL_size (a : Input) (s : Name) (u w : Bool) :
    (outL a s u w).length = width a := fit_length _ _

theorem gated_eq {a : Input} {s : Name} {u w : Bool}
    (hp : publicTarget a s u w) : gated a s u w = forward a s u w := by
  have hvalid : validL a (getL a s) = true := (Bool.and_eq_true_iff.mp hp.1).1
  obtain ⟨hr,hc,_⟩ := (incidence _ _ u w).mp ⟨hvalid,hp.2,rfl⟩
  have hfit := fit_eq (joint_size (r_width hr))
  cases u <;> cases w <;> simp [gated,forward,third,mask,outL,hfit] at *
  have hno : ¬ ((actual a (readL a (getL a s) true true)).1 = true ∧
      (actual a (readL a (getL a s) true true)).2 = true) := code_ok _
  exact (hno (by rw [hc]; exact ⟨rfl,rfl⟩)).elim

theorem copyR (hv : v 0 = false) (hg : Holds v (LG M z)) :
    Holds v (F0 M z) ↔ rawR M z v = gated z.val (rawL z v)
      (getX (rawR M z v)) (getY (rawR M z v)) := by
  obtain ⟨ha,hb,hc⟩ := left_rows hv hg
  obtain ⟨_,hx,hy⟩ := colors v M z
  rw [F0,holds_append,holds_append,holds_append,third_eq,
    holds_field ((congrArg List.length ha).trans (outL_size ..)),
    holds_field ((congrArg List.length hb).trans (outL_size ..)),
    holds_field ((congrArg List.length hc).trans (outL_size ..)),ha,hb,hc,hx,hy]
  rw [rawR,rightSize,show 3 + width z.val + width z.val + width z.val =
    1+(1+(1+(width z.val+(width z.val+width z.val)))) by omega,
    bits_cons,bits_cons,bits_cons,gated,List.cons.injEq,List.cons.injEq,List.cons.injEq]
  have hs (b i j : Bool) :
      (mask z.val b (outL z.val (rawL z v) i j)).length = width z.val := by
    cases b <;> simp [mask,outL_size]
  rw [split_bits _ _ _ _ _ _ (hs _ _ _),split_bits _ _ _ _ _ _ (hs _ _ _)]
  simp only [x,y,mask]
  grind

theorem accepted (hv : v 0 = false) (hg : Holds v (LG M z)) :
    Block.read v (LV M z) = true ∧ active M z v = true ∧ survives M z v = true ↔
      publicTarget z.val (rawL z v) (getX (rawR M z v)) (getY (rawR M z v)) := by
  obtain ⟨ha,ht,hd,hl⟩ := controls hv hg
  obtain ⟨_,hx,hy⟩ := colors v M z
  rw [hl,active,ha,ht,survives,hd,hx,hy,publicTarget,after,Bool.and_eq_true]
  rfl

/-- The exchange identity for the signed AND equations on the tape.
All intermediate gates including the two copies of the controls are required. -/
theorem exchange (M : Networks) (z : Known) (hv : v 0 = false) :
    (Holds v (LG M z) ∧ Block.read v (LV M z) = true ∧ active M z v = true ∧
      survives M z v = true ∧ Holds v (F M z)) ↔
    (Holds v (RG M z) ∧ Block.read v (RV M z) = true ∧ Holds v (G M z)) := by
  rw [F,G,holds_append,holds_append]
  constructor
  · rintro ⟨hl,ho,hx,hy,hf,hr⟩
    have hp := (accepted hv hl).mp ⟨ho,hx,hy⟩
    have he := (copyR hv hl).mp hf
    rw [gated_eq hp] at he
    obtain ⟨ht,hb⟩ := (middle ..).mp ⟨hp,he.symm⟩
    refine ⟨hr,?_,(copyL hv hr ht).mpr hb.symm,hl⟩
    rw [RV,read_port hv,outputR hv hr]
    exact ht
  · rintro ⟨hr,ho,hg,hl⟩
    rw [RV,read_port hv,outputR hv hr] at ho
    change checkR z.val (rawR M z v) = true at ho
    obtain ⟨hp,he⟩ := (middle ..).mpr ⟨ho,((copyL hv hr ho).mp hg).symm⟩
    obtain ⟨ho,hx,hy⟩ := (accepted hv hl).mpr hp
    exact ⟨hl,ho,hx,hy,(copyR hv hl).mpr (by rw [gated_eq hp,he]),hr⟩

end SmithOdd.Short.Tape
