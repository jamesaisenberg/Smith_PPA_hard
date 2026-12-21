module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import SmithOdd.Ring

/-!
Connectivity of a wiring can be tested by cuts. Each cut is a Boolean
function on the vertices. This representation retains disconnected circuits,
needs no choice of tour orientation and allows repeated wires.
-/

@[expose] public section
namespace SmithOdd.Network

variable {V : Type}

abbrev Wires (V : Type) := List (V × V)
abbrev Color (V : Type) := V → Bool

def Constant (f : Color V) := ∀ x y, f x = f y
def Respects (E : Wires V) (f : Color V) := ∀ e ∈ E, f e.1 = f e.2
def Joined (E : Wires V) := ∀ f : Color V, Respects E f → Constant f

def graph (E : Wires V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u,v) ∈ E ∨ (v,u) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem joined_iff (E : Wires V) : Joined E ↔ (graph E).Preconnected := by
  classical
  constructor
  · intro h x y
    let f (z : V) := decide ((graph E).Reachable x z)
    have r : Respects E f := by
      rintro ⟨a,b⟩ he
      change f a = f b
      by_cases hab : a = b
      · rw [hab]
      have hadj : (graph E).Adj a b := ⟨hab, Or.inl he⟩
      have hi : (graph E).Reachable x a ↔ (graph E).Reachable x b :=
        ⟨fun hx => hx.trans hadj.reachable, fun hx => hx.trans hadj.reachable.symm⟩
      simp [f, hi]
    have eq := h f r y x
    exact of_decide_eq_true (eq.trans (decide_eq_true (SimpleGraph.Reachable.refl x)))
  · intro h f r x y
    obtain ⟨w⟩ := h x y
    clear h
    induction w with
    | nil => rfl
    | @cons x y z adj _ ih =>
      apply Eq.trans _ ih
      rcases adj.2 with he|he
      · exact r (x,y) he
      · exact (r (y,x) he).symm

@[simp] theorem respects_cons {x y : V} {E : Wires V} {f : Color V} :
    Respects ((x,y)::E) f ↔ f x = f y ∧ Respects E f := by simp [Respects]

@[simp] theorem respects_append {a b : Wires V} {f : Color V} :
    Respects (a ++ b) f ↔ Respects a f ∧ Respects b f := by
  simp [Respects, or_imp, forall_and]

theorem joined_congr {a b : Wires V} (h : ∀ f, Respects a f ↔ Respects b f) :
    Joined a ↔ Joined b := by simp only [Joined, h]

/-- Record each incidence separately, including duplicates. -/
def ends (E : Wires V) : List V := E.flatMap fun e => [e.1,e.2]

theorem ends_length (E : Wires V) : (ends E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    change (a.1 :: a.2 :: ends E).length = _
    simp only [List.length_cons, ih]
    omega

private def parity (f : Color V) (l : List V) : Bool :=
  (l.map f).foldr Bool.xor false

private theorem parity_perm (f : Color V) {l r : List V} (h : l.Perm r) :
    parity f l = parity f r := by
  let : LeftCommutative Bool.xor := ⟨Bool.xor_left_comm⟩
  exact (h.map f).foldr_eq _

private theorem parity_twice (f : Color V) (l : List V) : parity f (l ++ l) = false := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hp : ((x::l) ++ (x::l)).Perm (x::x::(l++l)) :=
      List.Perm.cons x (List.perm_middle)
    rw [parity_perm f hp]
    change (f x ^^ (f x ^^ parity f (l++l))) = false
    simp [ih]

private theorem parity_ends {f : Color V} {E : Wires V} (h : Respects E f) (l : List V) :
    parity f (ends E ++ l) = parity f l := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨r,s⟩ := respects_cons.mp h
    change (f e.1 ^^ (f e.2 ^^ parity f (ends E ++ l))) = _
    rw [r, ih s, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Fewer than |V|-1 wires cannot connect V. Give each coloring its color
at one basepoint and the XOR across each wire. Connectivity would make this
a lossless binary code, contrary to the cardinalities. -/
theorem sparse [Fintype V] (a : V) (E : Wires V) (h : E.length + 1 < Fintype.card V) :
    ∃ f : Color V, Respects E f ∧ ¬Constant f := by
  classical
  let code (f : Color V) : Bool × (Fin E.length → Bool) :=
    (f a, fun i => f (E.get i).1 ^^ f (E.get i).2)
  have hn : ¬Function.Injective code := by
    intro hi
    have hc := Fintype.card_le_of_injective code hi
    simp only [Color, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool] at hc
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    rw [Nat.pow_succ, Nat.mul_comm] at lt
    exact Nat.not_le_of_gt lt hc
  obtain ⟨f,g,he,hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨fun v => f v ^^ g v, ?_, ?_⟩
  · intro e he'
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he'
    have hc := congrFun (congrArg Prod.snd he) i
    change (f (E.get i).1 ^^ f (E.get i).2) = (g (E.get i).1 ^^ g (E.get i).2) at hc
    exact (by decide : ∀ x y z w : Bool, (x ^^ y) = (z ^^ w) → (x ^^ z) = (y ^^ w))
      _ _ _ _ hc
  · intro hf
    apply hne
    funext x
    have hfa : f a = g a := congrArg Prod.fst he
    have heq := hf x a
    simp [hfa] at heq
    exact heq

end SmithOdd.Network

namespace SmithOdd.Network
variable {V : Type} {E : Wires V} {p x a b : V}

/-- The two missing wires account for exactly four incidences. -/
def OpenFour [Fintype V] (E : Wires V) (p x a b : V) : Prop :=
  let vs := (Finset.univ : Finset V).toList
  (ends E ++ [p,x,a,b]).Perm (vs ++ vs)

theorem OpenFour.parity4 [Fintype V] (h : OpenFour E p x a b)
    {f : Color V} (hr : Respects E f) : (f p ^^ f x) = (f a ^^ f b) := by
  have hc := (parity_perm f h).trans (parity_twice f _)
  rw [parity_ends hr] at hc
  change (f p ^^ (f x ^^ (f a ^^ (f b ^^ false)))) = false at hc
  exact (by decide : ∀ k l m n : Bool, (k ^^ (l ^^ (m ^^ (n ^^ false)))) = false →
    (k ^^ l) = (m ^^ n)) _ _ _ _ hc

theorem OpenFour.separating [Fintype V] (h : OpenFour E p x a b) :
    ∃ f : Color V, Respects E f ∧ ¬Constant f := by
  apply sparse p
  have he := h.length_eq
  simp only [List.length_append, ends_length, Finset.length_toList, Finset.card_univ,
    List.length_cons, List.length_nil] at he
  omega

def Rooted (E : Wires V) (p x a b : V) :=
  ∀ f : Color V, Respects E f → f p = f x → f p = f a → f p = f b → Constant f

private theorem root_of_joined (hj : Joined ((p,x)::(a,b)::E)) : Rooted E p x a b := by
  intro f hf hx ha hb
  exact hj f (by simp only [respects_cons]; exact ⟨hx,ha.symm.trans hb,hf⟩)

set_option maxHeartbeats 1000000 in
private theorem split_test : ∀ i j k l r s t u : Bool,
    (i ^^ j) = (k ^^ l) → (r ^^ s) = (t ^^ u) →
    ((i && r) ^^ (j && s)) = ((k && t) ^^ (l && u)) →
    (i = j → i = k → i = l → False) →
    (i ≠ j → r = s → r = t ∧ r = u) ∧
    (i ≠ k → r = t → r = s ∧ r = u) ∧
    (i ≠ l → r = u → r = s ∧ r = t) := by
  intro i j k l r s t u
  cases i <;> cases j <;> cases k <;> cases l <;> decide +revert +kernel

theorem OpenFour.classify [Fintype V] (h : OpenFour E p x a b) (r : Rooted E p x a b)
    {f : Color V} (hf : Respects E f) (hfc : ¬Constant f) :
    (Joined ((p,x)::(a,b)::E) ↔ f p ≠ f x) ∧
    (Joined ((p,a)::(x,b)::E) ↔ f p ≠ f a) ∧
    (Joined ((p,b)::(x,a)::E) ↔ f p ≠ f b) := by
  have hp := h.parity4 hf
  have ht (g : Color V) (hg : Respects E g) :=
    split_test _ _ _ _ _ _ _ _ hp (h.parity4 hg)
      (h.parity4 (f := fun v => f v && g v) (by
        intro e he
        simp only [hf e he, hg e he])) (fun hx ha hb => hfc (r f hf hx ha hb))
  have hm := (by decide : ∀ u v w z : Bool, (u ^^ v) = (w ^^ z) →
      (u = v → w = z) ∧ (u = w → v = z) ∧ (u = z → v = w)) _ _ _ _ hp
  simp only [Joined, respects_cons]
  refine ⟨⟨fun j eq => hfc (j f ⟨eq,hm.1 eq,hf⟩), ?_⟩,
    ⟨fun j eq => hfc (j f ⟨eq,hm.2.1 eq,hf⟩), ?_⟩,
    ⟨fun j eq => hfc (j f ⟨eq,hm.2.2 eq,hf⟩), ?_⟩⟩
  · rintro ne g ⟨hx,_,hg⟩
    obtain ⟨ha,hb⟩ := (ht g hg).1 ne hx
    exact r g hg hx ha hb
  · rintro ne g ⟨ha,_,hg⟩
    obtain ⟨hx,hb⟩ := (ht g hg).2.1 ne ha
    exact r g hg hx ha hb
  · rintro ne g ⟨hb,_,hg⟩
    obtain ⟨hx,ha⟩ := (ht g hg).2.2 ne hb
    exact r g hg hx ha hb

/-- The three-pairing rule for arbitrary exterior wires. -/
theorem global_xor [Fintype V] (h : OpenFour E p x a b) :
    Joined ((p,b)::(x,a)::E) ↔
      ¬(Joined ((p,x)::(a,b)::E) ↔ Joined ((p,a)::(x,b)::E)) := by
  by_cases r : Rooted E p x a b
  · obtain ⟨f,hf,hfc⟩ := h.separating
    obtain ⟨j,k,l⟩ := h.classify r hf hfc
    rw [l,j,k]
    exact (by decide : ∀ i j k l : Bool, (i ^^ j) = (k ^^ l) →
      (i ≠ l ↔ ¬(i ≠ j ↔ i ≠ k))) _ _ _ _ (h.parity4 hf)
  · have hj : ¬Joined ((p,x)::(a,b)::E) := fun j => r (root_of_joined j)
    have hk : ¬Joined ((p,a)::(x,b)::E) := fun j =>
      r (fun f hf hx ha hb => root_of_joined j f hf ha hx hb)
    have hl : ¬Joined ((p,b)::(x,a)::E) := fun j =>
      r (fun f hf hx ha hb => root_of_joined j f hf hb hx ha)
    simp [hj,hk,hl]

end SmithOdd.Network
