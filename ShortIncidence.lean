module

public import SmithOdd.LeafLookup
public import DartColor

@[expose] public section

/-! A direct four-incidence construction over the actual
Frontier input and the two proposal circuits. All tables are total functions.
No assumption is made on the well-formedness of the circuits. -/
namespace SmithOdd.Short
open Undirected Cslib.Complexity Cslib.BitString

abbrev Obj := Name × Name
abbrev Point := Bool × Obj

variable {a : Input} {u v : Name}

def tag (a : Input) (u v : Name) : Fin 3 :=
  Dart.color (wordLt v u) (rank a u v) (rank a v u)
    (wordLt (Book.neighbor a u false) u)

def encode (i : Fin 3) : Bool × Bool := (i == 1, i == 2)

theorem codes_iff : ∀ (i : Fin 3) (x y : Bool),
    Dart.codes i x y = true ↔ encode i = (x,y) := by decide

theorem encode_inj : ∀ i j, encode i = encode j → i = j := by decide

/-- Both the sort condition and the adjacency are checked. -/
def validL (a : Input) (l : Point) : Bool :=
  if l.1 then Book.edge a l.2.1 l.2.2
  else Book.alive a l.2.1 && (l.2.1 == l.2.2)

def validR (a : Input) (r : Obj) := adj a r.1 r.2

def actual (a : Input) (r : Obj) := encode (tag a r.1 r.2)

def leaf (a : Input) (l : Point) := !l.1 && oddAt a l.2.1

def first (a : Input) (l : Point) : Obj :=
  if l.1 then l.2 else (l.2.1,Book.neighbor a l.2.1 false)

def second (a : Input) (l : Point) : Obj :=
  if l.1 then l.2.swap else (l.2.1,Book.neighbor a l.2.1 true)

def opt1 (a : Input) (l : Point) := tag a (first a l).1 (first a l).2
def opt2 (a : Input) (l : Point) :=
  if leaf a l then (1 : Fin 3) else tag a (second a l).1 (second a l).2

def before (a : Input) (l : Point) (x y : Bool) :=
  Dart.allowed (opt1 a l) (opt2 a l) x y

def after (a : Input) (l : Point) (x y : Bool) :=
  before a l x y && !(leaf a l && x)

def readL (a : Input) (l : Point) (x y : Bool) :=
  if Dart.codes (opt1 a l) x y then first a l else second a l

def readR (r : Obj) (c : Bool) : Point :=
  (c, if c then if wordLt r.1 r.2 then r else r.swap else (r.1,r.1))

theorem neighbor_ok (h : live a u) (b : Bool)
    (hb : (!oddAt a u || !b) = true) :
    adj a u (Book.neighbor a u b) = true ∧ rank a u (Book.neighbor a u b) = b := by
  obtain ⟨w,hw,hr⟩ := (rank_exists u b).mpr ⟨h,hb⟩
  rw [←hr,Book.neighbor_rank hw]
  exact ⟨hw,rfl⟩

theorem rank_available (h : adj a u v = true) :
    (!oddAt a u || !rank a u v) = true :=
  ((rank_exists u _).mp ⟨v,h,rfl⟩).2

theorem forward_lt (h : adj a u v = true) : wordLt u v = true ↔ u < v :=
  Book.lt_iff ((adj_len (adj_symm h)).trans (adj_len h).symm)

theorem reverse_lt (h : adj a u v = true) : wordLt v u = !wordLt u v := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ←Bool.not_eq_true,
    forward_lt h, forward_lt (adj_symm h)]
  have hne : v ≠ u := by rintro rfl; simp [adj] at h
  exact ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (le_of_not_gt k) hne⟩

theorem diff_edge (h : adj a u v = true) : tag a u v ≠ tag a v u := by
  unfold tag
  rw [reverse_lt h]
  exact (Dart.opposite _ _ _ _ _).symm

variable {l : Point} {r : Obj}

theorem options_ne (h : validL a l = true) : opt1 a l ≠ opt2 a l := by
  rcases l with ⟨_|_,u,v⟩
  · simp only [validL,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq,
      Book.alive_iff] at h
    have hf := neighbor_ok h.1 false (by simp)
    simp only [opt1,opt2,first,second,leaf,Bool.false_eq_true,↓reduceIte,Bool.not_false,
      Bool.true_and]
    cases ho : oddAt a u
    · have hs := neighbor_ok h.1 true (by simp [ho])
      simp only [Bool.false_eq_true,↓reduceIte,tag,hf.2,hs.2]
      change Dart.color _ false _ (wordLt (Book.neighbor a u true) u) ≠ _
      exact Dart.tail _ _ _ _
    · simp only [↓reduceIte,tag,hf.2]
      exact Dart.leaf _ _ _
  · have hv := (Book.edge_iff.mp h).1
    exact diff_edge hv

theorem readR_valid (h : validR a r = true) (c : Bool) : validL a (readR r c) = true := by
  rcases r with ⟨u,v⟩
  change adj a u v = true at h
  cases c
  · change (Book.alive a u && (u == u)) = true
    simp [Book.alive_iff,show live a u from ⟨adj_len (adj_symm h),v,h⟩]
  · simp only [readR,validL,↓reduceIte]
    split
    · exact Book.edge_iff.mpr ⟨h,(forward_lt h).mp (by assumption)⟩
    · apply Book.edge_iff.mpr
      exact ⟨adj_symm h,(forward_lt (adj_symm h)).mp (by rw [reverse_lt h]; simp_all)⟩

def Inc (a : Input) (l : Point) (r : Obj) := validR a r = true ∧ readR r l.1 = l

theorem choices (h : validL a l = true) :
    Inc a l r ↔ r = first a l ∨ leaf a l = false ∧ r = second a l := by
  rcases l with ⟨_|_,u,v⟩
  · simp only [validL,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq,
      Book.alive_iff] at h
    obtain ⟨hu,rfl⟩ := h
    rcases r with ⟨s,t⟩
    change (adj a s t = true ∧ (false,s,s) = (false,u,u)) ↔
      (s,t) = (u,Book.neighbor a u false) ∨
      oddAt a u = false ∧ (s,t) = (u,Book.neighbor a u true)
    constructor
    · rintro ⟨ht,he⟩
      have hs := congrArg (fun x : Point => x.2.1) he
      change s = u at hs
      subst s
      have hn := Book.neighbor_rank ht
      have hr := rank_available ht
      cases hslot : rank a u t <;> rw [hslot] at hn hr
      · exact Or.inl (congrArg (Prod.mk u) hn.symm)
      · exact Or.inr ⟨by simpa using hr,congrArg (Prod.mk u) hn.symm⟩
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl,rfl⟩|⟨ho,rfl,rfl⟩)
      · exact ⟨(neighbor_ok hu false (by simp)).1,trivial,rfl,rfl⟩
      · exact ⟨(neighbor_ok hu true (by simp [ho])).1,trivial,rfl,rfl⟩
  · have hh := h
    change Book.edge a u v = true at hh
    obtain ⟨hv,hs⟩ := Book.edge_iff.mp hh
    have fw := (forward_lt hv).mpr hs
    have bw : wordLt v u = false := by simp [reverse_lt hv,fw]
    rcases r with ⟨s,t⟩
    simp only [Inc,readR,first,second,leaf,↓reduceIte,Bool.not_true,Bool.false_and,
      true_and,Prod.mk.injEq,Prod.swap_prod_mk]
    constructor
    · rintro ⟨_,he⟩
      split at he
      · exact Or.inl (Prod.mk.inj he)
      · exact Or.inr ⟨(Prod.mk.inj he).2,(Prod.mk.inj he).1⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨hv,by simp [fw]⟩
      · exact ⟨adj_symm hv,by simp [bw]⟩


theorem after_iff (h : validL a l = true) (x y : Bool) :
    after a l x y = true ↔
      actual a (first a l) = (x,y) ∨ leaf a l = false ∧ actual a (second a l) = (x,y) := by
  have hne := options_ne h
  unfold opt2 at hne
  unfold after before opt2
  cases he : leaf a l
  · simp only [he,Bool.false_eq_true,↓reduceIte] at hne ⊢
    rw [Dart.selects _ _ x y hne]
    simp [codes_iff,actual,opt1]
  · simp only [he,↓reduceIte,Bool.true_and] at hne ⊢
    rw [(Dart.veto _ x y hne).1]
    simp [codes_iff,actual,opt1]

theorem same_choice (h : validL a l = true) (hd : leaf a l = false) :
    actual a (first a l) ≠ actual a (second a l) := by
  have hh := options_ne h
  simp only [opt2,hd,Bool.false_eq_true,↓reduceIte] at hh
  exact fun he => hh (encode_inj _ _ he)

/-- The equality of incidence predicates before masking raw words. -/
theorem incidence (l : Point) (r : Obj) (x y : Bool) :
    (validL a l = true ∧ after a l x y = true ∧ readL a l x y = r) ↔
    (validR a r = true ∧ actual a r = (x,y) ∧ readR r l.1 = l) := by
  constructor
  · rintro ⟨hl,hp,rfl⟩
    have hpair : Inc a l (readL a l x y) ∧ actual a (readL a l x y) = (x,y) := by
      rw [choices hl,readL]
      split
      · rename_i he
        exact ⟨Or.inl rfl,(codes_iff ..).mp he⟩
      · rename_i he
        have hn : actual a (first a l) ≠ (x,y) := fun hc => he ((codes_iff ..).mpr hc)
        have h2 := ((after_iff hl x y).mp hp).resolve_left hn
        exact ⟨Or.inr ⟨h2.1,rfl⟩,h2.2⟩
    exact ⟨hpair.1.1,hpair.2,hpair.1.2⟩
  · rintro ⟨hr,hc,hl⟩
    have hvl : validL a l = true := hl ▸ readR_valid hr l.1
    have hn := (choices (r := r) hvl).mp ⟨hr,hl⟩
    refine ⟨hvl,(after_iff hvl x y).mpr ?_,?_⟩
    · rcases hn with rfl | ⟨hd,rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hd,hc⟩
    · unfold readL
      rcases hn with rfl | ⟨hd,rfl⟩
      · exact ite_eq_left ((codes_iff ..).mpr hc)
      · exact ite_eq_right fun he => same_choice hvl hd (((codes_iff ..).mp he).trans hc.symm)

theorem left_unique (hl : validL a l = true) (x y : Bool) :
    after a l x y = true ↔ ∃! r, Inc a l r ∧ actual a r = (x,y) := by
  constructor
  · intro hp
    obtain ⟨hr,hc,hh⟩ := (incidence _ _ x y).mp ⟨hl,hp,rfl⟩
    exact ⟨_,⟨⟨hr,hh⟩,hc⟩,fun z h => ((incidence _ _ _ _).mpr
      ⟨h.1.1,h.2,h.1.2⟩).2.2.symm⟩
  · rintro ⟨r,⟨⟨hr,he⟩,hc⟩,_⟩
    exact ((incidence _ _ _ _).mpr ⟨hr,hc,he⟩).2.1

theorem right_unique (hr : validR a r = true) (c : Bool) :
    ∃! l, Inc a l r ∧ l.1 = c := by
  refine ⟨readR r c,⟨⟨hr,rfl⟩,rfl⟩,?_⟩
  rintro l ⟨⟨_,he⟩,hc⟩
  rw [← hc,he]

def vertex (u : Name) : Point := (false,u,u)
def goodLeaf (a : Input) (u : Name) := u.length = a.1 ∧ oddAt a u = true

def deleted (a : Input) (l : Point) (x y : Bool) :=
  validL a l = true ∧ before a l x y = true ∧ after a l x y = false

theorem deleted_iff (l : Point) (x y : Bool) : deleted a l x y ↔
    goodLeaf a l.2.1 ∧ l = vertex l.2.1 ∧ x = true ∧ y = false := by
  have aux (hl : validL a l = true) (hd : leaf a l = true) :
      before a l x y = true ∧ after a l x y = false ↔ x = true ∧ y = false := by
    have hne := options_ne hl
    have hs : (before a l x y && x) = (x && !y) := by
      simp only [before,opt2,hd,↓reduceIte] at hne ⊢
      exact (Dart.veto _ x y hne).2
    unfold after
    rw [hd]
    cases hb : before a l x y <;> cases x <;> cases y <;> simp_all
  constructor
  · rintro ⟨hl,hb,ha⟩
    have hd : leaf a l = true := by simp [after,hb] at ha; exact ha.1
    obtain ⟨hx,hy⟩ := (aux hl hd).mp ⟨hb,ha⟩
    rcases l with ⟨c,u,v⟩
    simp [leaf] at hd
    simp [validL,hd.1,Book.alive_iff] at hl
    exact ⟨⟨hl.1.1,hd.2⟩,by simp [vertex,hd.1,hl.2],hx,hy⟩
  · rintro ⟨⟨hn,ho⟩,he,hx,hy⟩
    have hl : validL a l = true := by
      rw [he]
      simp [validL,vertex,Book.alive_iff,odd_live hn ho]
    have hd : leaf a l = true := by rw [he]; exact ho
    exact ⟨hl,(aux hl hd).mpr ⟨hx,hy⟩⟩

end SmithOdd.Short
