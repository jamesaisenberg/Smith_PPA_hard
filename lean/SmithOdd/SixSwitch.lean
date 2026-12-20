module

public import SmithOdd.Connectivity

/-!
The phase-selective switch in section 5 of the LEAF reduction.
Omission bits are in order along p,1,...,6,R, with true meaning omitted.
The cut test of SmithOdd.Network lets us express all outside graphs at once.
-/

@[expose] public section
namespace SmithOdd.SixSwitch
open Network

inductive Row where
  | bypass | change | hole1 | hole3 | hole5
  deriving DecidableEq, Repr

/-- The colors or the omissions, in order, with one extra slot at the left. -/
structure Seven where
  z : Bool
  u : Bool
  v : Bool
  w : Bool
  x : Bool
  y : Bool
  t : Bool
  deriving DecidableEq, Repr

def Row.hole : Row → ℕ
  | .bypass | .change => 0
  | .hole1 => 1
  | .hole3 => 3
  | .hole5 => 5

def Row.bits : Row → Seven
  | .bypass => ⟨false,true,false,true,false,true,false⟩
  | .change => ⟨true,false,true,false,true,false,true⟩
  | .hole1 => ⟨false,false,true,false,true,false,true⟩
  | .hole3 => ⟨false,true,false,false,true,false,true⟩
  | .hole5 => ⟨false,true,false,true,false,false,true⟩

def atVertex (j i : ℕ) (l r : Bool) : Prop :=
  if j = i then l = false ∧ r = false else l ≠ r

/-- If the hole is here, the entry has no omitted cycle edge. -/
def Legal (j : ℕ) (m : Seven) : Prop :=
  j ≤ 6 ∧ (j ≠ 0 → m.z = false) ∧
  atVertex j 1 m.z m.u ∧ atVertex j 2 m.u m.v ∧ atVertex j 3 m.v m.w ∧
  atVertex j 4 m.w m.x ∧ atVertex j 5 m.x m.y ∧ atVertex j 6 m.y m.t

theorem legal_rows (r : Row) : Legal r.hole r.bits := by
  cases r <;> simp [Legal, Row.bits, Row.hole, atVertex]

theorem classified {j : ℕ} {m : Seven} :
    Legal j m ↔ ∃ r : Row, j = r.hole ∧ m = r.bits := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,e,f,g⟩ := m
    have jcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      have := h.1
      omega
    rcases jcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Legal,atVertex] at h
    · cases a
      · exact ⟨.bypass,rfl,by simp [Row.bits]; grind⟩
      · exact ⟨.change,rfl,by simp [Row.bits]; grind⟩
    · exact ⟨.hole1,rfl,by simp [Row.bits]; grind⟩
    · grind
    · exact ⟨.hole3,rfl,by simp [Row.bits]; grind⟩
    · grind
    · exact ⟨.hole5,rfl,by simp [Row.bits]; grind⟩
    · grind
  · rintro ⟨r,rfl,rfl⟩
    exact legal_rows r

/-- A kept edge equates the colors of its endpoints. -/
def edgeOK (omitted l r : Bool) : Prop := omitted = false → l = r

/-- z is the color at q, the interior end of the cut at x. The six new
vertex colors are u,v,w,x,y,t. On the selected side we have already
suppressed the old routes from the physical entry to q and from r to b.
For a bypass the old entry instead has color P and q has prescribed color Q.
R is the untouched right end. -/
def Fits (row : Row) (P X A B Q R : Bool) (g : Seven) : Prop :=
  let m := row.bits
  let j := row.hole
  let left := if row = .bypass then P else g.z
  (row = .bypass → g.z = Q) ∧ (row = .change → g.z = P) ∧
  edgeOK m.z left g.u ∧ edgeOK m.u g.u g.v ∧ edgeOK m.v g.v g.w ∧
  edgeOK m.w g.w g.x ∧ edgeOK m.x g.x g.y ∧ edgeOK m.y g.y g.t ∧
  edgeOK m.t g.t R ∧
  (if j = 1 then P else g.u) = g.t ∧ g.v = X ∧
  (if j = 3 then P else g.w) = g.z ∧ g.x = A ∧
  (if j = 5 then P else g.y) = B

/-- Only boundary constraints. The three new holes induce one and
the same third pairing, independent of all other wires. -/
def Boundary (row : Row) (P X A B Q R : Bool) : Prop :=
  match row with
  | .bypass => P = R ∧ X = Q ∧ A = B
  | .change => P = A ∧ X = B
  | .hole1 | .hole3 | .hole5 => P = B ∧ X = A

def fill (row : Row) (P X A B Q : Bool) : Seven :=
  match row with
  | .bypass => ⟨Q,P,X,Q,A,B,P⟩
  | .change => ⟨P,X,X,P,A,B,X⟩
  | .hole1 => ⟨X,X,X,X,A,B,P⟩
  | .hole3 => ⟨P,P,X,X,A,B,P⟩
  | .hole5 => ⟨X,X,X,X,A,A,X⟩

theorem fits_iff (row : Row) (P X A B Q R : Bool) (g : Seven) :
    Fits row P X A B Q R g ↔ Boundary row P X A B Q R ∧ g = fill row P X A B Q := by
  cases g
  cases row <;> simp [Fits,Row.hole,Row.bits,edgeOK,Boundary,fill] <;> grind

theorem suppress (row : Row) (P X A B Q R : Bool) :
    (∃ g, Fits row P X A B Q R g) ↔ Boundary row P X A B Q R := by
  simp only [fits_iff]
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩

/-- Uniqueness of the extension in fits_iff prevents an invisible
detached component. In particular constant outside colors force every
internal vertex to have that color. -/
theorem anchor (row : Row) (c : Bool) (g : Seven) (h : Fits row c c c c c c g) :
    g = ⟨c,c,c,c,c,c,c⟩ := by
  rw [(fits_iff ..).mp h |>.2]
  cases row <;> rfl

variable {V : Type}

/-- The network with all seven auxiliary colors made explicit. In the
bypass case b labels the interior end r of the second cut. In the other
cases it is the endpoint b reached along the old r--b route. -/
def Physical (row : Row) (E : Wires V) (p x a b q r : V) : Prop :=
  ∀ f : Color V, ∀ g : Seven, Respects E f →
    Fits row (f p) (f x) (f a) (f b) (f q) (f r) g →
    Constant f ∧ ∀ v, g = ⟨f v,f v,f v,f v,f v,f v,f v⟩

def reduced (row : Row) (E : Wires V) (p x a b q r : V) : Wires V :=
  match row with
  | .bypass => (p,r)::(x,q)::(a,b)::E
  | .change => (p,a)::(x,b)::E
  | .hole1 | .hole3 | .hole5 => (p,b)::(x,a)::E

theorem physical_iff (row : Row) (E : Wires V) (p x a b q r : V) :
    Physical row E p x a b q r ↔ Joined (reduced row E p x a b q r) := by
  have eq (f : Color V) : Respects (reduced row E p x a b q r) f ↔
      Respects E f ∧ Boundary row (f p) (f x) (f a) (f b) (f q) (f r) := by
    cases row <;> simp only [reduced,Boundary,respects_cons] <;> tauto
  constructor
  · intro h f hf
    obtain ⟨he,hb⟩ := (eq f).mp hf
    obtain ⟨g,hg⟩ := (suppress ..).mpr hb
    exact (h f g he hg).1
  · intro h f g he hg
    have hc := h f ((eq f).mpr ⟨he,((fits_iff ..).mp hg).1⟩)
    refine ⟨hc,fun v => anchor row (f v) g ?_⟩
    rwa [hc p v,hc x v,hc a v,hc b v,hc q v,hc r v] at hg

theorem unchanged (E : Wires V) (p x a b q r : V) :
    Physical .bypass E p x a b q r ↔ Joined ((p,r)::(x,q)::(a,b)::E) :=
  physical_iff .bypass E p x a b q r

theorem switched (E : Wires V) (p x a b q r : V) :
    Physical .change E p x a b q r ↔ Joined ((p,a)::(x,b)::E) :=
  physical_iff .change E p x a b q r

/-- If the exterior is that of an unfinished 2-factor, each active
exit of the new interval realizes XOR. The restriction on the exterior
is the incidence-count condition in SmithOdd.Network.OpenFour. -/
theorem exit_xor [Fintype V] {row : Row} (hh : row.hole ≠ 0)
    {E : Wires V} {p x a b : V} (q r : V) (he : OpenFour E p x a b) :
    Physical row E p x a b q r ↔
      ¬(Joined ((p,x)::(a,b)::E) ↔ Physical .change E p x a b q r) := by
  rw [switched,physical_iff]
  cases row <;> first | exact global_xor he | exact (hh rfl).elim

theorem no_new_exit [Fintype V] {j : ℕ} {m : Seven} (hl : Legal j m) (hj : j ≠ 0)
    {E : Wires V} {p x a b : V} (q r : V) (he : OpenFour E p x a b)
    (h : Joined ((p,x)::(a,b)::E) ↔ Joined ((p,a)::(x,b)::E)) :
    ∃ row : Row, j = row.hole ∧ m = row.bits ∧ ¬ Physical row E p x a b q r := by
  obtain ⟨row,rfl,rfl⟩ := classified.mp hl
  refine ⟨row,rfl,rfl,?_⟩
  exact fun hp => (exit_xor hj q r he).mp hp (h.trans (switched ..).symm)

end SmithOdd.SixSwitch
