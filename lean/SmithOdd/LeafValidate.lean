module
public import SmithOdd.LeafLookup

/-! The validity checks reconstruct the whole input, including the
unused fields. This gives exactly one stored input per valid vertex. -/
@[expose] public section
namespace SmithOdd.Undirected.Book
open Cslib.Complexity

def checkL (a : Input) (s : Name) :=
  let u := lo a (activeL a s)
  let v := hi a (activeL a s)
  (alive a u && decide (s = leftForm a false (pack u u zero))) ||
    (edge a u v && (decide (s = leftForm a true (pack u v one)) ||
      decide (s = leftForm a false (pack u v two)) || decide (s = leftForm a true (pack u v three))))

def checkR (a : Input) (s : Name) :=
  let u := lo a (activeR a s)
  let v := hi a (activeR a s)
  let x := rank a u v
  edge a u v && (decide (s = rightForm a x false (pack u v zero)) ||
    decide (s = rightForm a (!x) false (pack u v one)) ||
    decide (s = rightForm a false true (pack u v two)) ||
    decide (s = rightForm a (rank a v u) false (pack u v three)))

variable {a : Input} {s : Name}

theorem lo_pack {u v : Name} (hu : u.length = a.1) (t : Name) :
    lo a (pack u v t) = u := List.take_left' hu

@[simp] theorem lo_edge (e : Edge a) (t : Name) : lo a (pack e.lo e.hi t) = e.lo :=
  (ends (length_lo e) (length_hi e) t).1
@[simp] theorem hi_edge (e : Edge a) (t : Name) : hi a (pack e.lo e.hi t) = e.hi :=
  (ends (length_lo e) (length_hi e) t).2.1
@[simp] theorem tag_edge (e : Edge a) (t : Name) : tag a (pack e.lo e.hi t) = t :=
  (ends (length_lo e) (length_hi e) t).2.2
@[simp] theorem good_edge (e : Edge a) : edge a e.lo e.hi = true :=
  edge_iff.mpr ⟨e.valid,e.sorted⟩

theorem checkL_iff : checkL a s = true ↔ ∃ l : Left a, l.ok ∧ s = L l := by
  constructor
  · let u := lo a (activeL a s)
    let v := hi a (activeL a s)
    simp only [checkL,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,alive_iff,edge_iff]
    rintro (⟨hl,he⟩|⟨⟨hv,hs⟩,he⟩)
    · exact ⟨.original u,hl,he⟩
    let e : Edge a := ⟨u,v,hs,hv⟩
    rcases he with (he|he)|he
    · exact ⟨.two e,trivial,he⟩
    · exact ⟨.four e,trivial,he⟩
    · exact ⟨.six e,trivial,he⟩
  rintro ⟨l,hl,rfl⟩
  simp only [checkL,read_L hl]
  cases l with
  | original u =>
    have hh : live a u := hl
    simp [L,leftName,Left.color,lo_pack hh.1,alive_iff.mpr hh]
  | two e | four e | six e => simp [L,leftName,Left.color]

theorem checkR_iff : checkR a s = true ↔ ∃ r : Right a, s = R r := by
  constructor
  · let u := lo a (activeR a s)
    let v := hi a (activeR a s)
    simp only [checkR,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,edge_iff]
    rintro ⟨⟨hv,hs⟩,he⟩
    let e : Edge a := ⟨u,v,hs,hv⟩
    rcases he with ((he|he)|he)|he
    · exact ⟨.one e,he⟩
    · exact ⟨.three e,he⟩
    · exact ⟨.five e,he⟩
    · exact ⟨.seven e,he⟩
  rintro ⟨r,rfl⟩
  simp only [checkR,read_R]
  cases r <;> simp [R,rightName,Right.color]

end SmithOdd.Undirected.Book
