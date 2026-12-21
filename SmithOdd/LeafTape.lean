module

public import SmithOdd.LeafBook
public import SmithOdd.Records

@[expose] public section

/-! The two tapes occupy disjoint intervals. Three additional gates
make the selector inputs and their conjunction accessible by wire number. -/
namespace SmithOdd.Undirected.Book
open Cslib.Complexity Pairing Pairing.Schedule Pairing.Block Pairing.Net Pairing.Script
open Pairing.Record (window_add bits_add bits_cons holds_append names_append field names_field
  requireOne Within holds_field ordered_field)

variable (M : Books) (z : Known)

def stop := 0 + leftWidth z.val + M.left.k z
def A := stop M z + 1
def T := stop M z + 2
def spanL := stop M z + 3
def x := spanL M z + 1
def y := spanL M z + 2
def spanR := rightWidth z.val + M.right.k z

def DL := M.left.D z 0
def DR := M.right.D z (spanL M z)
def port (d : Data) (i : ℕ) := d.2.getD i cold
def stamp : List Gate :=
  [(A M z,port (DL M z) 1,port (DL M z) 1),
   (T M z,port (DL M z) 2,port (DL M z) 2),
   (spanL M z,(A M z,false),(T M z,false))]
def LG := (DL M z).1 ++ stamp M z
def RG := (DR M z).1
def LC := requireOne (port (DL M z) 0) :: eqs (LG M z)
def RC := requireOne (port (DR M z) 0) :: eqs (RG M z)

def extra (s : Name) : Name :=
  let a := flagA z.val s
  let t := flagT z.val s
  [a,t,a && t]
def leftTape (l : Left z.val) := L l ++ M.left.extend z (L l) ++ extra z (L l)
def rightTape (r : Right z.val) := R r ++ M.right.extend z (R r)
def LS (v : Setting) (l : Left z.val) := bits v 0 (spanL M z) = leftTape M z l
def RS (v : Setting) (r : Right z.val) := bits v (spanL M z) (spanR M z) = rightTape M z r

variable {M z} {v : Setting} {l : Left z.val} {r : Right z.val}

theorem left_len (M : Books) (hl : l.ok) : (leftTape M z l).length = spanL M z := by
  simp [leftTape,extra,(M.left.realizes z).length _ (length_L hl),length_L hl,spanL,stop,Nat.add_assoc]

theorem right_len (M : Books) (r : Right z.val) : (rightTape M z r).length = spanR M z := by
  simp [rightTape,(M.right.realizes z).length _ (length_R r),length_R r,spanR]

theorem read_port (hv : v 0 = false) (d : Data) (i : ℕ) :
    Block.read v (port d i) = (d.2.map (Block.read v)).getD i false := by
  rw [port,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases d.2[i]? <;> simp [Block.read,cold,hv]

theorem outputL (hv : v 0 = false) (hg : Holds v (DL M z).1) :
    (DL M z).2.map (Block.read v) = leftOut z.val (bits v 0 (leftWidth z.val)) :=
  (M.left.realizes z).output 0 v hv hg

theorem outputR (hv : v 0 = false) (hg : Holds v (RG M z)) :
    (DR M z).2.map (Block.read v) = rightOut z.val (bits v (spanL M z) (rightWidth z.val)) :=
  (M.right.realizes z).output _ v hv hg

theorem stamp_iff (hv : v 0 = false) (hg : Holds v (DL M z).1) :
    Holds v (stamp M z) ↔
      bits v (stop M z) 3 = extra z (bits v 0 (leftWidth z.val)) := by
  have ha := read_port hv (DL M z) 1
  have ht := read_port hv (DL M z) 2
  rw [outputL hv hg] at ha ht
  change _ = flagA _ _ at ha
  change _ = flagT _ _ at ht
  change _ ↔ [v (A M z),v (T M z),v (spanL M z)] = _
  simp only [Holds,stamp,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    and_true,ha,ht,Bool.and_self,extra,List.cons.injEq]
  simp [Block.read]
  grind

theorem LS_iff (hv : v 0 = false) (hl : l.ok) :
    LS M z v l ↔ bits v 0 (leftWidth z.val) = L l ∧ Holds v (LG M z) := by
  have len := (M.left.realizes z).length _ (length_L hl)
  rw [LS,leftTape,spanL,stop,Nat.zero_add,bits_add,bits_add,← Nat.add_assoc 0 (leftWidth z.val) (M.left.k z),LG,holds_append]
  have h := (M.left.realizes z).exact 0 v hv
  constructor
  · intro he
    obtain ⟨h1,h2⟩ := List.append_inj he (by simp [len,length_L hl])
    obtain ⟨hu,hext⟩ := List.append_inj h1 ((length_bits _ _ _).trans (length_L hl).symm)
    have hg := h.mpr (by rwa [hu])
    refine ⟨hu,hg,(stamp_iff hv hg).mpr ?_⟩
    rwa [hu]
  rintro ⟨hu,hg,hs⟩
  rw [show 0 + leftWidth z.val + M.left.k z = stop M z from rfl,(stamp_iff hv hg).mp hs]
  rw [h.mp hg,hu]

theorem RS_iff (hv : v 0 = false) :
    RS M z v r ↔ bits v (spanL M z) (rightWidth z.val) = R r ∧ Holds v (RG M z) := by
  rw [RS,rightTape,spanR,bits_add,RG,DR,(M.right.realizes z).exact _ v hv]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := List.append_inj h ((length_bits _ _ _).trans (length_R r).symm)
    exact ⟨h1,by rwa [h1]⟩
  rintro ⟨h1,h2⟩
  rw [h2,h1]

theorem require_iff (d : Lit) : eval (requireOne d) v true = true ↔ Block.read v d = true := by
  rcases d with ⟨i,b⟩
  simp only [eval,requireOne,test,neg,Block.read]
  cases v i <;> cases b <;> simp

theorem LC_iff (M : Books) (z : Known) (hv : v 0 = false) :
    Pass v (LC M z) ↔ ∃ l, l.ok ∧ LS M z v l := by
  rw [LC,pass_cons,require_iff,pass_eqs,read_port hv]
  constructor
  · rintro ⟨h,hg⟩
    rw [outputL hv ((holds_append ..).mp hg).1] at h
    obtain ⟨l,hl,hu⟩ := checkL_iff (a := z.val) (s := bits v 0 (leftWidth z.val)) |>.mp h
    exact ⟨l,hl,(LS_iff hv hl).mpr ⟨hu,hg⟩⟩
  rintro ⟨l,hl,hs⟩
  obtain ⟨hu,hg⟩ := (LS_iff hv hl).mp hs
  refine ⟨?_,hg⟩
  rw [outputL hv ((holds_append ..).mp hg).1,hu]
  exact (checkL_iff (a := z.val) (s := L l)).mpr ⟨l,hl,rfl⟩

theorem RC_iff (M : Books) (z : Known) (hv : v 0 = false) :
    Pass v (RC M z) ↔ ∃ r, RS M z v r := by
  rw [RC,pass_cons,require_iff,pass_eqs,read_port hv]
  constructor
  · rintro ⟨h,hg⟩
    rw [outputR hv hg] at h
    obtain ⟨r,hu⟩ := checkR_iff (a := z.val) (s := bits v (spanL M z) (rightWidth z.val)) |>.mp h
    exact ⟨r,(RS_iff hv).mpr ⟨hu,hg⟩⟩
  rintro ⟨r,hs⟩
  obtain ⟨hu,hg⟩ := (RS_iff hv).mp hs
  refine ⟨?_,hg⟩
  rw [outputR hv hg,hu]
  exact (checkR_iff (a := z.val) (s := R r)).mpr ⟨r,rfl⟩

theorem LS.controls (hs : LS M z v l) (hv : v 0 = false) (hl : l.ok) :
    v (A M z) = l.colors.A ∧ v (T M z) = l.colors.T ∧
    v (spanL M z) = (l.colors.A && l.colors.T) ∧ Block.read v (port (DL M z) 3) = l.leaf := by
  obtain ⟨hu,hg⟩ := (LS_iff hv hl).mp hs
  obtain ⟨hg,ht⟩ := (holds_append ..).mp hg
  have he := (stamp_iff hv hg).mp ht
  obtain ⟨ha,hb,hc⟩ := flags hl
  rw [hu,extra,ha,hb] at he
  change [v (A M z),v (T M z),v (spanL M z)] = _ at he
  simp only [List.cons.injEq,and_true] at he
  rw [read_port hv,outputL hv hg,hu]
  exact ⟨he.1,he.2.1,he.2.2,hc⟩

theorem LS.color (hs : LS M z v l) : v 1 = l.color := by
  have hn : ∃ k, spanL M z = 1+k := by unfold spanL; exact ⟨stop M z + 2, by omega⟩
  obtain ⟨k,hk⟩ := hn
  rw [LS,hk,bits_cons,leftTape,L,leftForm,List.cons_append,List.cons_append] at hs
  exact (List.cons.inj hs).1

theorem RS.color (hs : RS M z v r) : (v (x M z),v (y M z)) = r.color := by
  obtain ⟨k,hk⟩ : ∃ k, spanR M z = 1+(1+k) := by
    unfold spanR rightWidth
    exact ⟨1+size z.val+size z.val+size z.val+M.right.k z,by omega⟩
  rw [RS,hk,bits_cons,bits_cons,rightTape,R,rightForm,List.cons_append,List.cons_append] at hs
  exact Prod.ext (List.cons.inj hs).1 (List.cons.inj (List.cons.inj hs).2).1

end SmithOdd.Undirected.Book
