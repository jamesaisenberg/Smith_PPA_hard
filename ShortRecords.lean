module

public import ShortIncidence

@[expose] public section

/-! Raw masked records and the two field equations. The validity tests below reject
noncanonical encodings. The equivalence is for *all* words, including malformed ones. -/
namespace SmithOdd.Short
open Undirected Cslib.Complexity

variable {a : Input} {u v s t : Name} {l : Point} {r : Obj} {x y : Bool}

def width (a : Input) := a.1 + a.1
def mask (a : Input) (b : Bool) (w : Name) := if b then w else zeroVertex (width a)
def joint (r : Obj) : Name := r.1 ++ r.2
def third (x y : Bool) := !x && !y

def formL (a : Input) (l : Point) : Name :=
  l.1 :: (mask a (!l.1) (joint l.2) ++ mask a l.1 (joint l.2))

def formR (a : Input) (p : Bool × Bool) (r : Obj) : Name :=
  let z := third p.1 p.2
  p.1 :: p.2 :: z :: (mask a z (joint r) ++ (mask a p.1 (joint r) ++ mask a p.2 (joint r)))

def peel (a : Input) (s : Name) : Obj := (s.take a.1,(s.drop a.1).take a.1)
def getC (s : Name) := s.getD 0 false
def getX (t : Name) := t.getD 0 false
def getY (t : Name) := t.getD 1 false

def getL (a : Input) (s : Name) : Point :=
  (getC s,peel a (if getC s then (s.drop 1).drop (width a) else (s.drop 1).take (width a)))

def getR (a : Input) (t : Name) : Obj :=
  let d := width a
  let u := t.drop 3
  peel a (if getX t then (u.drop d).take d else if getY t then (u.drop d).drop d else u.take d)

def checkL (a : Input) (s : Name) : Bool :=
  validL a (getL a s) && (s == formL a (getL a s))
def checkR (a : Input) (t : Name) : Bool :=
  let r := getR a t
  validR a r && (t == formR a (actual a r) r)

/-- Each output field is precomputed using a fixed color, then gated by z, x, y. -/
def forward (a : Input) (s : Name) (x y : Bool) : Name :=
  let out := fun b c => joint (readL a (getL a s) b c)
  let z := third x y
  x :: y :: z :: (mask a z (out false false) ++
    (mask a x (out true false) ++ mask a y (out false true)))

def backward (a : Input) (t : Name) (c : Bool) : Name :=
  let out := fun b => joint (readR (getR a t) b).2
  c :: (mask a (!c) (out false) ++ mask a c (out true))

def publicSource (a : Input) (s : Name) (x y : Bool) :=
  checkL a s = true ∧ before a (getL a s) x y = true

def publicTarget (a : Input) (s : Name) (x y : Bool) :=
  checkL a s = true ∧ after a (getL a s) x y = true

def change (a : Input) (s : Name) (x y : Bool) :=
  publicSource a s x y ∧ ¬publicTarget a s x y

def widths (a : Input) (r : Obj) := r.1.length = a.1 ∧ r.2.length = a.1

theorem r_width (hr : validR a r = true) : widths a r :=
  ⟨adj_len (adj_symm hr),adj_len hr⟩

theorem l_width (hl : validL a l = true) : widths a l.2 := by
  rcases l with ⟨_|_,u,v⟩
  · simp [validL,Book.alive_iff] at hl
    exact ⟨hl.1.1,hl.2 ▸ hl.1.1⟩
  · exact r_width (Book.edge_iff.mp hl).1

@[simp] theorem mask_size (a : Input) : (zeroVertex (width a)).length = width a :=
  length_zeroVertex _

theorem joint_size (hw : widths a r) : (joint r).length = width a := by
  simp [width,joint,hw.1,hw.2]

theorem peel_joint (hw : widths a r) : peel a (joint r) = r := by
  simp [peel,joint,List.take_left' hw.1,List.drop_left' hw.1,List.take_of_length_le hw.2.le]

theorem length_L (hl : validL a l = true) : (formL a l).length = 1 + 2 * width a := by
  cases hc : l.1 <;> simp [formL,hc,mask,joint_size (l_width hl)] <;> omega

theorem code_ok : ∀ k, ¬ ((encode k).1 = true ∧ (encode k).2 = true) := by decide

theorem length_R (hr : validR a r = true) :
    (formR a (actual a r) r).length = 3 + 3 * width a := by
  simp [formR,mask,apply_ite List.length,joint_size (r_width hr)]
  omega

theorem read_L (hl : validL a l = true) : getL a (formL a l) = l := by
  have hw := l_width hl
  cases hc : l.1 <;> simp [getL,getC,formL,hc,mask,List.take_left' (joint_size hw),
    List.drop_left' (mask_size a),peel_joint hw] <;> rw [←hc]

theorem read_R (hr : validR a r = true) :
    getR a (formR a (actual a r) r) = r := by
  have hw := r_width hr
  have hh : ¬ ((actual a r).1 = true ∧ (actual a r).2 = true) := code_ok _
  cases hx : (actual a r).1 <;> cases hy : (actual a r).2 <;>
    simp [getR,getX,getY,formR,hx,hy,mask,third,List.take_left' (joint_size hw),
      List.drop_left' (mask_size a),peel_joint hw] at hh ⊢

theorem left_valid (hl : validL a l = true) : checkL a (formL a l) = true := by
  simp [checkL,read_L hl,hl]

theorem right_valid (hr : validR a r = true) :
    checkR a (formR a (actual a r) r) = true := by
  simp [checkR,read_R hr,hr]

theorem backward_eq : backward a t (getC s) = formL a (readR (getR a t) (getC s)) := by
  cases getC s <;> simp [backward,formL,mask,readR]

theorem forward_eq {x y : Bool} (hxy : ¬(x = true ∧ y = true)) :
    forward a s x y = formR a (x,y) (readL a (getL a s) x y) := by
  cases x <;> cases y <;> simp [forward,formR,mask,third] at *

theorem middle (s t : Name) :
    (publicTarget a s (getX t) (getY t) ∧ forward a s (getX t) (getY t) = t) ↔
    (checkR a t = true ∧ backward a t (getC s) = s) := by
  constructor
  · rintro ⟨⟨hs,hp⟩,he⟩
    simp [checkL] at hs
    let r := readL a (getL a s) (getX t) (getY t)
    obtain ⟨hr,hcolor,hleft⟩ := (incidence _ r _ _).mp ⟨hs.1,hp,rfl⟩
    have hxy : ¬(getX t = true ∧ getY t = true) := by
      have hk : ¬((actual a r).1 = true ∧ (actual a r).2 = true) := code_ok _
      rwa [hcolor] at hk
    rw [forward_eq hxy, ← hcolor] at he
    change formR a (actual a r) r = t at he
    refine ⟨he ▸ right_valid hr,?_⟩
    have hread : getR a t = r := by rw [←he]; exact read_R hr
    rw [backward_eq,hread,show readR r (getC s) = getL a s from hleft]
    exact hs.2.symm
  · rintro ⟨ht,he⟩
    simp [checkR] at ht
    rw [backward_eq] at he
    have hl := readR_valid ht.1 (getC s)
    have hg : readR (getR a t) (getL a s).1 = getL a s := by
      calc
        _ = getL a (formL a (readR (getR a t) (getC s))) := (read_L hl).symm
        _ = getL a s := congrArg _ he
    have hc : actual a (getR a t) = (getX t,getY t) := by
      have := congrArg (fun w => (getX w,getY w)) ht.2
      exact this.symm
    obtain ⟨hl',hp,hr⟩ := (incidence _ _ _ _).mpr ⟨ht.1,hc,hg⟩
    have hxy : ¬(getX t = true ∧ getY t = true) := by
      have hk : ¬((actual a (getR a t)).1 = true ∧ (actual a (getR a t)).2 = true) := code_ok _
      rwa [hc] at hk
    refine ⟨⟨?_,hp⟩,?_⟩
    · exact (congrArg (checkL a) he.symm).trans (left_valid hl)
    · rw [forward_eq hxy,hr,←hc]
      exact ht.2.symm


def key (a : Input) (u : Name) := formL a (vertex u)
def unpack (a : Input) (s : Name) := (s.drop 1).take a.1

theorem recover_key (hu : goodLeaf a u) : unpack a (key a u) = u := by
  simp [key,unpack,formL,mask,vertex,joint,List.append_assoc,List.take_left' hu.1]

theorem change_iff :
    change a s x y ↔ ∃ u, goodLeaf a u ∧ key a u = s ∧ x = true ∧ y = false := by
  constructor
  · rintro ⟨⟨hcheck,hb⟩,hn⟩
    have hafter := Bool.eq_false_iff.mpr (fun h => hn ⟨hcheck,h⟩)
    simp [checkL] at hcheck
    obtain ⟨hu,hv,hx,hy⟩ := (deleted_iff _ _ _).mp ⟨hcheck.1,hb,hafter⟩
    exact ⟨_,hu,(congrArg (formL a) hv.symm).trans hcheck.2.symm,hx,hy⟩
  · rintro ⟨u,hu,rfl,rfl,rfl⟩
    have hd : deleted a (vertex u) true false := (deleted_iff ..).mpr ⟨hu,rfl,rfl,rfl⟩
    simp [change,publicSource,publicTarget,key,left_valid hd.1,read_L hd.1,hd.2.1,hd.2.2]

def knownKey (z : Known) := key z.val (zeroVertex z.val.1)
theorem zeroGood (z : Known) : goodLeaf z.val (zeroVertex z.val.1) :=
  ⟨length_zeroVertex _,z.property⟩

theorem startChange (z : Known) : change z.val (knownKey z) true false :=
  change_iff.mpr ⟨_,zeroGood z,rfl,rfl,rfl⟩

def Find (z : Known) (w : Name) := change z.val w true false ∧ w ≠ knownKey z

theorem find_iff (z : Known) (w : Name) :
    Find z w ↔ Other z (unpack z.val w) ∧ key z.val (unpack z.val w) = w := by
  rw [Find,change_iff,other_iff]
  constructor
  · rintro ⟨⟨u,hu,rfl,_⟩,hn⟩
    rw [recover_key hu]
    exact ⟨⟨hu.1,hu.2,fun he => hn (congrArg (key z.val) he)⟩,rfl⟩
  · rintro ⟨⟨h1,h2,h3⟩,he⟩
    refine ⟨⟨_,⟨h1,h2⟩,he,rfl,rfl⟩,fun hk => h3 ?_⟩
    rw [hk,knownKey,recover_key (zeroGood z)]

end SmithOdd.Short
