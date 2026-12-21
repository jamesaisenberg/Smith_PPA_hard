import WireNames
/-! Count the unsuppressed labels exactly. The two chord tips are
internal core vertices, so neither occurs in the wire matching. -/
namespace SmithOdd.Short.Geometry
open Hub Network Pairing Undirected

def untipped (n : ℕ) := ((positive n).erase 11).erase 17

theorem untipped_mem (k n : ℕ) :
    k ∈ untipped n ↔ k ≠ 17 ∧ k ≠ 11 ∧ 0 < k ∧ k < n := by
  have hp : (positive n).Nodup := List.nodup_range.tail
  rw [untipped,(hp.erase _).mem_erase_iff,hp.mem_erase_iff,positive_mem]

theorem body_ends (C : ChordRing) (hl : C.l = 11) (hn : 17 < C.n) :
    (ends C.body).Perm (positive C.r ++ (untipped C.n).map (C.r+·)) := by
  have hp : (positive C.n).Nodup := List.nodup_range.tail
  have hx : 11 ∈ positive C.n := positive_mem.mpr ⟨by decide,by omega⟩
  have hy : 17 ∈ (positive C.n).erase 11 := hp.mem_erase_iff.mpr
    ⟨by decide,positive_mem.mpr ⟨by decide,hn⟩⟩
  have hs := ((List.perm_cons_erase hx).trans (.cons _ (List.perm_cons_erase hy))).map (C.r+·)
  rw [List.map_cons,List.map_cons] at hs
  have h : ((C.r+11) :: (C.r+17) :: ends C.body).Perm
      (positive C.r ++ (positive C.n).map (C.r+·)) := by
    have ht := C.cover
    rw [hl] at ht
    exact ht
  exact ((h.trans ((hs.append_left _).trans (List.perm_middle.trans
    (.cons _ List.perm_middle)))).cons_inv).cons_inv

namespace Frame
variable (F : Frame)
def bare (i : ℕ) := (untipped (F.B.size i)).map (F.B.pos i)
def line := (List.range (F.B.size 0)).map (F.B.pos 0)
def outside := 0 :: 1 :: (F.line ++ F.B.children.flatMap F.bare)
def sockets := F.B.children.map (F.B.pos 0)

theorem bare_mem (x i : ℕ) :
    x ∈ F.bare i ↔ ∃ k, (k ≠ 17 ∧ k ≠ 11 ∧ 0 < k ∧ k < F.B.size i) ∧ F.B.pos i k = x := by
  simp [bare,untipped_mem]

theorem line_mem (x : ℕ) : x ∈ F.line ↔ ∃ k < F.B.size 0, F.B.pos 0 k = x := by
  simp [line]

theorem core_bare {i x : ℕ} (hi : i ∈ F.B.children) (hx : x ∈ F.bare i) :
    x ∈ F.B.core.vertices := by
  obtain ⟨_,⟨_,_,_,hk⟩,rfl⟩ := (F.bare_mem ..).mp hx
  exact F.B.pos_mem (F.B.child hi) hk

theorem outside_nd : F.outside.Nodup := by
  have hn : (F.B.children.flatMap F.bare).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i hi
      have hd : (untipped (F.B.size i)).Nodup := (List.nodup_range.tail.erase 11).erase 17
      exact hd.map_on fun k hk l hl eq => ((F.B.pos_eq (F.B.child hi)
        ((untipped_mem ..).mp hk).2.2.2 (F.B.child hi)
        ((untipped_mem ..).mp hl).2.2.2).mp eq).2
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp F.S.nodup)
    intro i j hi hj h
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,⟨_,_,_,hk⟩,rfl⟩ := (F.bare_mem ..).mp hx
    obtain ⟨l,⟨_,_,_,hl⟩,he⟩ := (F.bare_mem ..).mp hy
    exact h (((F.B.pos_eq (F.B.child hj) hl (F.B.child hi) hk).mp he).1.symm)
  have hl : F.line.Nodup := List.nodup_range.map_on fun i hi j hj he =>
    ((F.B.pos_eq F.B.root (List.mem_range.mp hi) F.B.root (List.mem_range.mp hj)).mp he).2
  have hv (x) (hx : x ∈ F.line ++ F.B.children.flatMap F.bare) : x ∈ F.B.core.vertices ∧ x ≠ 0 := by
    rcases List.mem_append.mp hx with hh|hh
    · obtain ⟨_,hk,rfl⟩ := (F.line_mem _).mp hh
      exact ⟨F.B.pos_mem F.B.root hk,F.B.pos_ne _ _⟩
    obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hh
    refine ⟨F.core_bare hi hh,?_⟩
    obtain ⟨_,_,rfl⟩ := (F.bare_mem ..).mp hh
    exact F.B.pos_ne _ _
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => F.one_out (hv _ h).1,
    List.nodup_append.mpr ⟨hl,hn,?_⟩⟩⟩
  · intro h
    rcases List.mem_cons.mp h with h|h
    · contradiction
    exact (hv _ h).2 rfl
  rintro x hx y hy rfl
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hy
  obtain ⟨_,⟨_,_,_,hk⟩,rfl⟩ := (F.bare_mem ..).mp hh
  obtain ⟨_,hl,he⟩ := (F.line_mem _).mp hx
  exact F.B.child_ne hi (((F.B.pos_eq F.B.root hl (F.B.child hi) hk).mp he).1.symm)

theorem no_tip {i k : ℕ} (hi : i ∈ F.B.children) (hk : k < F.B.size i) :
    ¬ F.Tip (F.B.pos i k) ↔ k ≠ 11 ∧ k ≠ 17 := by
  constructor
  · exact fun h => ⟨fun e => h ⟨i,hi,.inl (congrArg _ e)⟩,fun e => h ⟨i,hi,.inr (congrArg _ e)⟩⟩
  · rintro ⟨h1,h2⟩ ⟨j,hj,he|he⟩
    · exact h1 (((F.B.pos_eq (F.B.child hi) hk (F.B.child hj) (F.lt11 hj)).mp he).2)
    · exact h2 (((F.B.pos_eq (F.B.child hi) hk (F.B.child hj) (F.lt17 hj)).mp he).2)

theorem socket_busy {i : ℕ} (hi : i ∈ F.B.children) : F.B.pos 0 i ∉ F.ends := by
  intro he
  have hk := F.B.bound i hi
  rcases (F.mem_ends _).mp he with hh|hh|hh
  · exact F.one_out (hh ▸ F.B.pos_mem F.B.root hk)
  · exact F.B.child_ne hi (((F.B.pos_eq F.B.root hk F.B.root (F.B.zero_lt F.B.root)).mp hh).2)
  · exact ((F.B.pos_free F.B.root hk).mp hh.1).2 ⟨rfl,hi⟩

theorem split_outside : F.outside.Perm (F.sockets ++ F.ends) := by
  have hn : F.sockets.Nodup := List.Nodup.map_on (fun i hi j hj he =>
    ((F.B.pos_eq F.B.root (F.B.bound _ hi) F.B.root (F.B.bound _ hj)).mp he).2) F.S.nodup
  have hd : (F.sockets ++ F.ends).Nodup := by
    refine List.nodup_append.mpr ⟨hn,F.nd,?_⟩
    rintro x hx y hy rfl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact F.socket_busy hi hy
  apply (List.perm_ext_iff_of_nodup F.outside_nd hd).mpr
  intro x
  rw [outside,List.mem_cons,List.mem_cons,List.mem_append,List.mem_append,F.mem_ends]
  constructor
  · rintro (rfl|rfl|hl|hb)
    · exact .inr (.inr (.inr ⟨List.mem_cons_self,by
        rintro ⟨_,_,h|h⟩ <;> exact F.B.pos_ne _ _ h.symm⟩))
    · exact .inr (.inl rfl)
    · obtain ⟨i,hi,rfl⟩ := (F.line_mem _).mp hl
      by_cases hm : i ∈ F.B.children
      · exact .inl (List.mem_map_of_mem hm)
      by_cases he : i = 0
      · subst i; exact .inr (.inr (.inl rfl))
      exact .inr (.inr (.inr ⟨(F.B.pos_free F.B.root hi).mpr ⟨he,fun h => hm h.2⟩,
        F.root_clear hi⟩))
    · obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨k,⟨hn,hm,hp,hk⟩,rfl⟩ := (F.bare_mem ..).mp hb
      exact .inr (.inr (.inr ⟨(F.B.pos_free (F.B.child hi) hk).mpr
        ⟨hp.ne',fun h => F.B.child_ne hi h.1⟩,(F.no_tip hi hk).mpr ⟨hm,hn⟩⟩))
  · rintro (hs|rfl|rfl|⟨hf,ht⟩)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      exact .inr (.inr (.inl ((F.line_mem _).mpr ⟨i,F.B.bound _ hi,rfl⟩)))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl ((F.line_mem _).mpr ⟨0,F.B.zero_lt F.B.root,rfl⟩)))
    rcases (F.B.mem_core _).mp (F.B.free_core hf) with rfl|⟨i,hi,k,hk,rfl⟩
    · exact .inl rfl
    rcases F.B.mem_rings.mp hi with rfl|hc
    · exact .inr (.inr (.inl ((F.line_mem _).mpr ⟨_,hk,rfl⟩)))
    obtain ⟨h1,h2⟩ := (F.no_tip hc hk).mp ht
    have hp := ((F.B.pos_free hi hk).mp hf).1
    exact .inr (.inr (.inr (List.mem_flatMap.mpr ⟨_,hc,(F.bare_mem ..).mpr
      ⟨_,⟨h2,h1,Nat.pos_of_ne_zero hp,hk⟩,rfl⟩⟩)))

end Frame
end SmithOdd.Short.Geometry
#print axioms SmithOdd.Short.Geometry.Frame.split_outside
