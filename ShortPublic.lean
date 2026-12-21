module

public import ShortOrder

@[expose] public section

/-! Public settings. The word on the tape, including every internal gate and
both copies of A,T, is uniquely determined by its raw left record. -/
namespace SmithOdd.Short.Tape
open Cslib.Complexity Undirected Pairing Pairing.Schedule Pairing.Block Pairing.Net
open Pairing.Record (window_add bits_add bits_cons bits_equal bits_zero holds_append)
open Undirected.Book (port read_port split_bits)

variable (M : Networks) (z : Known)

def blank (v : Setting) := ∀ i ∈ names (F M z), v i = false
def hit (v : Setting) :=
  Holds v (LG M z) ∧ Block.read v (LV M z) = true ∧ blank M z v ∧
    active M z v = true ∧ survives M z v = false

def size := T M z + spanR M z
def leftTape (s : Name) := (s ++ M.left.extend z s) ++ [flagA z.val s,flagT z.val s]
def publicTape (s : Name) := leftTape M z s ++ (true :: zeroVertex (1 + tailR M z))
def setting (s : Name) (i : ℕ) := (false :: publicTape M z s).getD i false

variable {M z} {v : Setting} {s : Name}

theorem rawHit (hv : v 0 = false) :
    hit M z v ↔ Holds v (LG M z) ∧ blank M z v ∧
      change z.val (rawL z v) (v (x M z)) (v (y M z)) := by
  rw [hit,change,publicSource,publicTarget,after,Bool.and_eq_true]
  apply and_congr_right
  intro hg
  obtain ⟨ha,ht,hd,hl⟩ := controls hv hg
  rw [active,survives,ha,ht,hd,hl]
  simp only [SelectorBlock.new,SelectorBlock.old,flagA,flagT,flagD,before,Dart.allowed,
    Bool.eq_false_iff]
  tauto

theorem LG_iff (hv : v 0 = false) :
    Holds v (LG M z) ↔
      bits v (0+leftSize z.val) (M.left.k z) = M.left.extend z (rawL z v) ∧
      bits v (stop M z) 2 = [flagA z.val (rawL z v),flagT z.val (rawL z v)] := by
  rw [LG,holds_append]
  refine Iff.trans (and_congr_right ?_) (and_congr_left (fun _ => (M.left.realizes z).exact 0 v hv))
  have haux (hg : Holds v (DL M z).1) : Holds v (stamp M z) ↔
      bits v (stop M z) 2 = [flagA z.val (rawL z v),flagT z.val (rawL z v)] := by
    have ho := outputL hv hg
    change _ ↔ [v (A M z),v (T M z)] = _
    simp only [Holds,stamp,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      read_port hv,ho,Bool.and_self]
    simp [leftOut]
  exact haux

theorem left_iff (hv : v 0 = false) (hs : s.length = leftSize z.val) :
    bits v 0 (T M z) = leftTape M z s ↔ rawL z v = s ∧ Holds v (LG M z) := by
  have hk := (M.left.realizes z).length s hs
  rw [T,stop,Nat.zero_add,leftTape,split_bits _ _ _ _ _ _ (by simp [hk,hs]),
    split_bits _ _ _ _ _ _ hs,LG_iff hv]
  change ((rawL z v = s ∧ _) ∧ _) ↔ _
  simp only [and_assoc]
  apply and_congr_right
  intro h
  rw [h]
  simp [stop]

theorem tail_iff (M : Networks) (z : Known) (v : Setting) :
    bits v (T M z) (spanR M z) = true :: zeroVertex (1+tailR M z) ↔
      v (x M z) = true ∧ v (y M z) = false ∧ blank M z v := by
  have h : spanR M z = 1 + (1 + tailR M z) := by unfold spanR rightSize tailR; omega
  have he : zeroVertex (1+tailR M z) = false :: zeroVertex (tailR M z) := by
    simp [zeroVertex,Nat.add_comm 1,List.replicate_succ]
  rw [h,he,bits_cons,bits_cons,List.cons.injEq,List.cons.injEq,bits_zero,blank,F_names]
  rfl

theorem key_length (_M : Networks) {u : Name} (hu : goodLeaf z.val u) :
    (key z.val u).length = leftSize z.val := by
  have hh : validL z.val (vertex u) = true := by
    simp [validL,vertex,Book.alive_iff,odd_live hu.1 hu.2]
  rw [key,length_L hh,leftSize]
  omega

theorem left_length (M : Networks) (hs : s.length = leftSize z.val) :
    (leftTape M z s).length = T M z := by
  simp [leftTape,T,stop,(M.left.realizes z).length _ hs,hs,Nat.add_assoc]

theorem tape_length (M : Networks) (hs : s.length = leftSize z.val) :
    (publicTape M z s).length = size M z := by
  simp [publicTape,left_length M hs,size,spanR,tailR,rightSize]; omega

theorem full_iff (hv : v 0 = false) (hs : s.length = leftSize z.val) :
    bits v 0 (size M z) = publicTape M z s ↔
      (rawL z v = s ∧ Holds v (LG M z)) ∧
      (v (x M z) = true ∧ v (y M z) = false ∧ blank M z v) := by
  rw [size,publicTape,split_bits _ _ _ _ _ _ (left_length M hs),left_iff hv hs,
    Nat.zero_add,tail_iff]

theorem hit_iff (hv : v 0 = false) :
    hit M z v ↔ ∃ s, change z.val s true false ∧ bits v 0 (size M z) = publicTape M z s := by
  rw [rawHit hv]
  constructor
  · rintro ⟨hg,hb,hc⟩
    obtain ⟨u,hu,he,hx,hy⟩ := change_iff.mp hc
    exact ⟨_,change_iff.mpr ⟨u,hu,rfl,rfl,rfl⟩,(full_iff hv (key_length M hu)).mpr
      ⟨⟨he.symm,hg⟩,hx,hy,hb⟩⟩
  · rintro ⟨s,hc,hs⟩
    obtain ⟨u,hu,rfl,_⟩ := change_iff.mp hc
    obtain ⟨⟨he,hg⟩,hx,hy,hb⟩ := (full_iff hv (key_length M hu)).mp hs
    exact ⟨hg,hb,by rw [he,hx,hy]; exact hc⟩

theorem setting_bits (M : Networks) (hs : s.length = leftSize z.val) :
    bits (setting M z s) 0 (size M z) = publicTape M z s := by
  apply List.ext_getElem ((length_bits ..).trans (tape_length M hs).symm)
  intro i hi hj
  simp [bits,window,setting,List.getD_eq_getElem?_getD,hj,Nat.add_comm 1]

theorem setting_hit (M : Networks) (hc : change z.val s true false) : hit M z (setting M z s) := by
  obtain ⟨u,hu,rfl,_⟩ := change_iff.mp hc
  exact (hit_iff (by rfl : setting M z (key z.val u) 0 = false)).mpr
    ⟨_,hc,setting_bits M (key_length M hu)⟩

theorem decode (hv : v 0 = false) (hc : change z.val s true false)
    (he : bits v 0 (size M z) = publicTape M z s) : rawL z v = s := by
  obtain ⟨u,hu,rfl,_⟩ := change_iff.mp hc
  exact ((full_iff hv (key_length M hu)).mp he).1.1

end SmithOdd.Short.Tape
