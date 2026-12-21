module
public import SmithOdd.Net

/-! Translate a raw Boolean circuit code to one signed AND equation
per gate. The stored bit at an OR gate is its complement. Invalid or
missing arguments read false, as in Frontier's total code evaluator. -/
@[expose] public section

namespace SmithOdd.Pairing.Net.Code

open Block Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

abbrev Raw := Op × List ℕ
abbrev RawList := List Raw

def empty : Raw := (.const false,[])
def sign (op : Op) := decide (op = .or)
def signAt (n : ℕ) (G : RawList) (j : ℕ) :=
  if j < n then false else sign (G.getD (j-n) empty).1

def wire (o n : ℕ) (G : RawList) (j : ℕ) : Lit :=
  if j < n+G.length then (o+1+j,signAt n G j) else (0,false)

def arg (o n : ℕ) (G : RawList) (g : Raw) (i : ℕ) :=
  wire o n G (g.2.getD i (n+G.length))

def pair (op : Op) (x y : Lit) : Lit × Lit :=
  match op with
  | .const b => ((0,b),(0,true))
  | .not => (neg x,(0,true))
  | .and => (x,y)
  | .or => (neg x,neg y)

def one (o n : ℕ) (G : RawList) (g : Raw) : Gate :=
  (o+n+1+G.length,pair g.1 (arg o n G g 0) (arg o n G g 1))

def gates (o n : ℕ) (G : RawList) : List Gate :=
  (List.range G.length).map fun j => one o n (G.take j) (G.getD j empty)

def compile (n : ℕ) (C : CircuitCode) (o : ℕ) : Data :=
  (gates o n C.1,C.2.map (wire o n C.1))

def run (u : List Bool) (G : RawList) := evalCode interpretation false u G

def extend (n : ℕ) (G : RawList) (u : List Bool) :=
  (List.range G.length).map fun j =>
    (run u G).getD (n+j) false ^^ sign (G.getD j empty).1

def result (vs : List Bool) (g : Raw) :=
  interpretation g.1 fun a => g.2[a.val]?.elim false (vs.getD · false)

variable {n o i j : ℕ} {G : RawList} {g : Raw} {v : Schedule.Setting} {u : List Bool}

@[simp] theorem length_gates (o n : ℕ) (G : RawList) : (gates o n G).length = G.length := by
  simp [gates]

@[simp] theorem length_extend (n : ℕ) (G : RawList) (u : List Bool) :
    (extend n G u).length = G.length := by simp [extend]

@[simp] theorem length_run (u : List Bool) (G : RawList) : (run u G).length = u.length + G.length :=
  length_evalCode interpretation false u G

theorem run_append (u : List Bool) (G : RawList) (g : Raw) :
    run u (G ++ [g]) = run u G ++ [result (run u G) g] :=
  evalCode_append_singleton interpretation false u G g

theorem gates_append (o n : ℕ) (G : RawList) (g : Raw) :
    gates o n (G ++ [g]) = gates o n G ++ [one o n G g] := by
  simp only [gates,List.length_append,List.length_singleton,List.range_succ,List.map_append,
    List.map_singleton,List.take_left,List.getD_eq_getElem?_getD,List.getElem?_append_right
      (Nat.le_refl G.length),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
  refine congrArg (· ++ [one o n G g]) (List.map_congr_left ?_)
  intro i hi
  have hl := List.mem_range.mp hi
  rw [List.take_append_of_le_length hl.le,List.getElem?_append_left hl]

theorem extend_append (hu : u.length = n) (G : RawList) (g : Raw) :
    extend n (G ++ [g]) u = extend n G u ++ [result (run u G) g ^^ sign g.1] := by
  have hl : n+G.length = (run u G).length := by simp [hu]
  simp only [extend,List.length_append,List.length_singleton,List.range_succ,List.map_append,
    List.map_singleton,run_append,List.getD_eq_getElem?_getD,List.getElem?_append_right
      (Nat.le_refl G.length),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,hl,
    List.getElem?_append_right (Nat.le_refl (run u G).length)]
  refine congrArg (· ++ [result (run u G) g ^^ sign g.1]) (List.map_congr_left ?_)
  intro i hi
  have hg := List.mem_range.mp hi
  rw [List.getElem?_append_left hg,List.getElem?_append_left (by omega : n+i < (run u G).length)]

theorem targets (o n : ℕ) (G : RawList) : names (gates o n G) = window (o+n) G.length := by
  simp only [gates,names,window,List.range'_eq_map_range,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [one,(List.mem_range.mp hi).le]

theorem wire_bound (o n : ℕ) (G : RawList) (j : ℕ) :
    (wire o n G j).1 ∈ 0 :: window o (n+G.length) := by
  unfold wire
  split
  · exact List.mem_cons_of_mem _ (window_mem.mpr (by dsimp; omega))
  exact List.mem_cons_self

theorem one_inputs (o n : ℕ) (G : RawList) (g : Raw) :
    Inputs (fun y => y ∈ 0 :: window o (n+G.length)) (one o n G g) := by
  have aux (i : ℕ) : (arg o n G g i).1 ∈ 0 :: window o (n+G.length) := wire_bound _ _ _ _
  have h0 := aux 0
  have h1 := aux 1
  unfold Inputs one
  cases g.1 <;> simp only [pair,neg,h0,h1,List.mem_cons_self,and_self]

theorem ordered (o n : ℕ) (G : RawList) :
    Ordered (fun y => y ∈ 0 :: window o n) (gates o n G) := by
  intro P g R he
  have hi : P.length < G.length := by
    have hl := length_gates o n G
    rw [he,List.length_append,List.length_cons] at hl
    omega
  have hg : g = one o n (G.take P.length) (G.getD P.length empty) := by
    have h := congrArg (fun L => L.getD P.length (0,(0,false),(0,false))) he
    simpa [gates,List.getD_eq_getElem?_getD,hi] using h.symm
  have hp : names P = window (o+n) P.length := by
    have hh := targets o n G
    rw [he,names,List.map_append,window,List.range'_eq_map_range] at hh
    have h' := congrArg (List.take (names P).length) hh
    simp only [names,List.length_map,← List.map_take,List.take_range,
      min_eq_left hi.le] at h'
    simpa [names,window,List.range'_eq_map_range] using h'
  have hx (y : ℕ) (hy : y ∈ 0 :: window o (n+(G.take P.length).length)) :
      y ∈ 0 :: window o n ∨ y ∈ names P := by
    simp only [List.mem_cons,window_mem,hp,List.length_take,min_eq_left hi.le] at *
    omega
  rw [hg]
  have h := one_inputs o n (G.take P.length) (G.getD P.length empty)
  exact ⟨hx _ h.1,hx _ h.2⟩

end SmithOdd.Pairing.Net.Code
