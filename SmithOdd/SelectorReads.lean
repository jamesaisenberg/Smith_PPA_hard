module
public import SmithOdd.SelectorWriter
public import SmithOdd.SixSwitch

/-!
Arbitrary ordinary reads on the return from 13 to 0. Chain records the
coloring of each individual signal and imposes the end connections.
The result works for all orders, signed directions and intermediate
assignments of the other dormant reads.
-/

@[expose] public section
namespace SmithOdd.SelectorReads

open Pairing Network SixSwitch
abbrev Paint := Color ℕ
abbrev Reads := List (Bool × Bool)

def first (rev : Bool) := if rev then 7 else 2
def last (rev : Bool) := if rev then 2 else 7

def caps : Wiring := [(3,4),(5,6)]
def ext (rev : Bool) : Wiring := [(0,last rev),(1,first rev)] ++ caps
def word (rev : Bool) : Wiring :=
  if rev then [(5,4),(3,2),(7,6),(1,4)] else [(2,3),(4,5),(6,7),(1,3)]

def uniform (f : Paint) (x : Bool) := ∀ i, 2 ≤ i → i < 8 → f i = x

def segment (r : Bool × Bool) (g : Paint) (x y : Bool) : Prop :=
  Respects (signal 2 r.1 ++ caps) g ∧ g (first r.2) = x ∧ g (last r.2) = y

private theorem empty (g : Paint) : Respects [] g := by simp [Respects]

theorem segment_iff (r : Bool × Bool) (g : Paint) (x y : Bool) :
    segment r g x y ↔ x = y ∧ uniform g x := by
  have he : uniform g x ↔
      g 2 = x ∧ g 3 = x ∧ g 4 = x ∧ g 5 = x ∧ g 6 = x ∧ g 7 = x := by
    unfold uniform
    constructor
    · intro h; exact ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide),
        h 4 (by decide) (by decide), h 5 (by decide) (by decide),
        h 6 (by decide) (by decide), h 7 (by decide) (by decide)⟩
    · intro h i hi hi'
      have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      grind
  rw [he]
  rcases r with ⟨_|_,_|_⟩ <;>
    simp [segment, signal, first, last, caps, empty] <;> grind

def Chain : Reads → List Paint → Bool → Bool → Prop
  | [], [], x, y => x = y
  | r :: rs, g :: gs, x, y => ∃ z, segment r g x z ∧ Chain rs gs z y
  | _, _, _, _ => False

theorem chain_iff (rs : Reads) (gs : List Paint) (x y : Bool) :
    Chain rs gs x y ↔ x = y ∧ rs.length = gs.length ∧ ∀ g ∈ gs, uniform g x := by
  induction rs generalizing gs x with
  | nil => cases gs <;> simp [Chain]
  | cons r rs ih =>
    cases gs <;> cases x <;> cases y <;> simp [Chain,segment_iff,ih] <;> tauto

theorem chain_iff_eq (rs : Reads) (x y : Bool) : (∃ gs, Chain rs gs x y) ↔ x = y := by
  constructor
  · rintro ⟨gs,h⟩
    exact ((chain_iff ..).mp h).1
  · rintro rfl
    refine ⟨rs.map (fun _ => fun _ => x), (chain_iff ..).mpr ⟨rfl,by simp,?_⟩⟩
    intro g hg
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
    exact fun _ _ _ => rfl

/-- The rest of the special child at Y1, with 0--1 and 0--13 cut. -/
def body (a : Bool) : Wiring :=
  (ChordCore.target true).tail ++ (ChordCore.exterior a).tail

theorem body_iff (a : Bool) (f : Paint) :
    Respects (body a) f ↔ ∀ i, 1 ≤ i → i < 14 → f i = f 1 := by
  have he : (∀ i, 1 ≤ i → i < 14 → f i = f 1) ↔
      f 2 = f 1 ∧ f 3 = f 1 ∧ f 4 = f 1 ∧ f 5 = f 1 ∧ f 6 = f 1 ∧ f 7 = f 1 ∧ f 8 = f 1 ∧ f 9 = f 1 ∧ f 10 = f 1 ∧ f 11 = f 1 ∧ f 12 = f 1 ∧ f 13 = f 1 := by
    constructor
    · intro h; exact ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide), h 5 (by decide) (by decide), h 6 (by decide) (by decide), h 7 (by decide) (by decide), h 8 (by decide) (by decide), h 9 (by decide) (by decide), h 10 (by decide) (by decide), h 11 (by decide) (by decide), h 12 (by decide) (by decide), h 13 (by decide) (by decide)⟩
    · intro h i hi h'
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      grind
  rw [he]
  cases a <;> simp [body,ChordCore.exterior,ChordCore.target,signal,empty] <;> grind

def around (a rev : Bool) (left right : Reads) (f g : Paint) (L R : List Paint) :=
  Respects (body a) g ∧ f 0 = g 0 ∧ f 1 = g 1 ∧ Respects caps f ∧
    Chain left L (g 13) (f (first rev)) ∧ Chain right R (f (last rev)) (g 0)

theorem around_iff (a rev : Bool) (left right : Reads) (f : Paint) :
    (∃ g L R, around a rev left right f g L R) ↔ Respects (ext rev) f := by
  simp only [ext, List.cons_append, List.nil_append, respects_cons]
  constructor
  · rintro ⟨g,L,R,h,h0,h1,hc,hl,hr⟩
    obtain ⟨el,_⟩ := (chain_iff ..).mp hl
    obtain ⟨er,_⟩ := (chain_iff ..).mp hr
    have eh := (body_iff a g).mp h 13 (by decide) (by decide)
    exact ⟨h0.trans er.symm, h1.trans (eh.symm.trans el), hc⟩
  · rintro ⟨h0,h1,hc⟩
    let g : Paint := fun i => if i = 0 then f 0 else f 1
    obtain ⟨L,hl⟩ := (chain_iff_eq left _ _).mpr h1
    obtain ⟨R,hr⟩ := (chain_iff_eq right _ _).mpr h0.symm
    exact ⟨g,L,R,(body_iff a g).mpr (fun i hi _ => by simp [g,show i ≠ 0 by omega]),
      rfl,rfl,hc,hl,hr⟩

theorem anchored {a rev : Bool} {left right : Reads} {f g : Paint}
    {L R : List Paint} (h : around a rev left right f g L R)
    (hf : ∀ i < 8, f i = f 0) :
    (∀ i < 14, g i = f 0) ∧ (∀ t ∈ L, uniform t (f 0)) ∧ (∀ t ∈ R, uniform t (f 0)) := by
  obtain ⟨h,h0,h1,_,hl,hr⟩ := h
  have hg (i : ℕ) (hi : i < 14) : g i = f 0 := by
    by_cases hz : i = 0
    · rw [hz,h0]
    exact ((body_iff a g).mp h i (by omega) hi).trans
      (h1.symm.trans (hf 1 (by decide)))
  have lt := (chain_iff ..).mp hl
  have rt := (chain_iff ..).mp hr
  rw [hg 13 (by decide)] at lt
  rw [hf _ (show last rev < 8 by cases rev <;> decide)] at rt
  exact ⟨hg,lt.2.2,rt.2.2⟩

theorem through {a rev : Bool} {left right : Reads} {f g : Paint}
    {L R : List Paint} (h : around a rev left right f g L R)
    {w : Wiring} (hw : w ∈ history initial8 (word rev)) (hr : Respects w f) :
    (∀ i < 8, f i = f 0) ∧ (∀ i < 14, g i = f 0) ∧
    (∀ t ∈ L, uniform t (f 0)) ∧ (∀ t ∈ R, uniform t (f 0)) := by
  have hs : (history initial8 (word rev)).all
      (fun W => oneCircuit 8 W (ext rev)) = true := by
    cases rev <;> decide +kernel
  have he := (around_iff a rev left right f).mp ⟨g,L,R,h⟩
  have hc := ChordCore.visited_eq (w := w) (u := ext rev) (n := 8)
    (List.all_eq_true.mp hs w hw) (respects_append.mpr ⟨hr,he⟩)
  exact ⟨hc,anchored h hc⟩

def prior (rev : Bool) (i : Fin 4) : Wiring :=
  ((word rev).take i.val).foldl step initial8
def cmd (rev : Bool) (i : Fin 4) := ((word rev)[i.val]?).getD (0,0)
def rest (rev : Bool) (i : Fin 4) :=
  removeAt (cmd rev i).1 (removeAt 0 (prior rev i))
def mask (rev : Bool) (i : Fin 4) : ℕ :=
  ((if rev then [29,5,101,125] else [249,225,129,153])[i.val]?).getD 0
def paint (rev : Bool) (i : Fin 4) (k : ℕ) := (mask rev i).testBit k

theorem local_cuts : ∀ (rev : Bool) (i : Fin 4),
    let f := paint rev i
    let x := partner 0 (prior rev i)
    let c := cmd rev i
    ((ext rev ++ rest rev i).all fun e => f e.1 == f e.2) = true ∧
    f 0 = f c.2 ∧ f x = f c.1 ∧
    ((List.range 8).any fun k => f k != f 0) = true := by
  decide +kernel

/-- Every new exit in every one of the four switches has a nonconstant
compatible coloring, even in the presence of arbitrarily many other
dormant reads. The parameters q and r are unused in active rows. -/
theorem switch_cut (a rev : Bool) (left right : Reads) (i : Fin 4)
    (q r : Bool) (row : Row) (hj : row.hole ≠ 0) :
    ∃ f g L R aux,
      around a rev left right f g L R ∧ Respects (rest rev i) f ∧
      Fits row (f 0) (f (partner 0 (prior rev i))) (f (cmd rev i).1) (f (cmd rev i).2) q r aux ∧
      ∃ k < 8, f k ≠ f 0 := by
  obtain ⟨ha,hb,hc,hn⟩ := local_cuts rev i
  let f := paint rev i
  have hr : Respects (ext rev ++ rest rev i) f :=
    fun e he => beq_iff_eq.mp (List.all_eq_true.mp ha e he)
  obtain ⟨he,ht⟩ := respects_append.mp hr
  obtain ⟨g,L,R,hw⟩ := (around_iff a rev left right f).mpr he
  have hb' : Boundary row (f 0) (f (partner 0 (prior rev i))) (f (cmd rev i).1)
      (f (cmd rev i).2) q r := by
    cases row <;> first | exact ⟨hb,hc⟩ | exact (hj rfl).elim
  obtain ⟨aux,haux⟩ := (suppress ..).mpr hb'
  exact ⟨f,g,L,R,aux,hw,ht,haux,by simpa [List.any_eq_true] using hn⟩


/-- Inserting dormant occurrences along the return wire does not change
the writer test against any wiring of the original 58-vertex region. -/
def opened (a f : Bool) : Wiring := (SelectorWriter.writer a f).erase (0,13)

def JoinedChain (a f : Bool) (w : Wiring) (rs : Reads) :=
  ∀ g h : Paint, ∀ gs, SelectorWriter.Agree g h → Respects (opened a f) g →
    Chain rs gs (g 13) (g 0) → Respects w h →
    (∀ i < 27, g i = h 0) ∧ (∀ i < 72, h i = h 0) ∧
    (∀ t ∈ gs, uniform t (h 0))

theorem open_iff (a f : Bool) (g : Paint) :
    Respects (SelectorWriter.writer a f) g ↔ Respects (opened a f) g ∧ g 13 = g 0 := by
  have mem : (0,13) ∈ SelectorWriter.writer a f := by
    cases a <;> cases f <;> decide +kernel
  have hp : ((0,13) :: opened a f).Perm (SelectorWriter.writer a f) :=
    (List.perm_cons_erase mem).symm
  have he : Respects (SelectorWriter.writer a f) g ↔ Respects ((0,13)::opened a f) g :=
    ⟨fun h e he => h _ (hp.mem_iff.mp he),fun h e he => h _ (hp.mem_iff.mpr he)⟩
  rw [he]
  rw [respects_cons,eq_comm (a:=g 0),and_comm]

theorem joined_chain_iff (a f : Bool) (w : Wiring) (rs : Reads) :
    JoinedChain a f w rs ↔ SelectorWriter.Connected a f w := by
  constructor
  · intro hj g h ha hw hc
    obtain ⟨ho,he⟩ := (open_iff ..).mp hw
    obtain ⟨gs,hg⟩ := (chain_iff_eq rs _ _).mpr he
    exact ⟨(hj g h gs ha ho hg hc).1,(hj g h gs ha ho hg hc).2.1⟩
  · intro hj g h gs ha ho hg hc
    obtain ⟨he,_,hu⟩ := (chain_iff ..).mp hg
    obtain ⟨hl,hr⟩ := hj g h ha ((open_iff ..).mpr ⟨ho,he⟩) hc
    rw [hl 13 (by decide)] at hu
    exact ⟨hl,hr,hu⟩

theorem old_exits (a f : Bool) (rs : Reads) {j : ℕ} {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Exit 58 19 25 j c m) :
    ¬ JoinedChain a f (ChordChild.physical j c m) rs := by
  rw [joined_chain_iff]
  exact SelectorWriter.reject_active _ _ h

theorem old_phases (a f : Bool) (rs : Reads) {c : Bool} {m : ℕ → Bool}
    (h : ChordParity.Passive 58 19 25 c m) :
    JoinedChain a f (ChordChild.physical 0 c m) rs ↔ f = true := by
  rw [joined_chain_iff]
  exact SelectorWriter.passive_status _ _ h

end SmithOdd.SelectorReads
