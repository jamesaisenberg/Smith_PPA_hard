module
public import SmithOdd.HubAssembly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Uniform cost of one word per declared ring. -/
@[expose] public section

namespace SmithOdd.Hub

open Pairing Network Tape Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

namespace Word

structure Poly (enc : α ↪ List Bool) (w : α → Word) : Prop where
  initial : ComputableInPolyTime (fun x => (w x).W) enc encEdgeList
  first : ComputableInPolyTime (fun x => (w x).first) enc encPair
  cmds : ComputableInPolyTime (fun x => (w x).cmds) enc encEdgeList

variable {w : α → Word}

theorem Poly.size (h : Word.Poly enc w) :
    ComputableInPolyTime (fun x => (w x).size) enc encUnary := by
  have hc := (length_list encPair).comp h.cmds
  exact (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hc)).unary_add'
    (.const 6)

theorem Poly.wires (h : Word.Poly enc w) {loc name : α → ℕ → ℕ}
    (hl : Names enc loc) (hb : Names enc name) :
    ComputableInPolyTime (fun x => (w x).wires (loc x) (name x)) enc encEdgeList :=
  body_poly h.initial h.first h.cmds hl hb

end Word

namespace Collection

structure Poly (enc : α ↪ List Bool) (C : α → Collection) : Prop where
  shape : Shape.Poly enc (fun x => (C x).S)
  words : Word.Poly (encProd enc encNat) (fun z : α × ℕ => (C z.1).word z.2)
  loc : Names (encProd enc encNat) (fun z : α × ℕ => (C z.1).loc z.2)
  name : Names (encProd enc encNat) (fun z : α × ℕ => (C z.1).name z.2)
  fixed : ComputableInPolyTime (fun x => (C x).fixed) enc encEdgeList
  bridges : ComputableInPolyTime (fun x => (C x).bridges) enc encEdgeList

variable {C : α → Collection}

theorem Poly.emitted (h : Collection.Poly enc C) :
    ComputableInPolyTime (fun x => (C x).emitted) enc encEdgeList :=
  h.fixed.listAppend' (flatMapWithInput h.shape.sized.rings (h.words.wires h.loc h.name))

end Collection

structure Assembly (α : Type) where
  data : α → Collection
  placed : ∀ x, (data x).WellPlaced
  start : α → Move
  bits : α → ℕ → Bool
  valid : ∀ x, (start x).Valid (data x).S.board
  accepted : ∀ x, (data x).Accept (start x) (bits x)

namespace Assembly

variable (C : Assembly α)

def plan : Plan α where
  raw x := (C.data x).raw (C.placed x)
  start := C.start
  bits := C.bits
  valid := C.valid
  accepted x := ((C.data x).accept_iff (C.placed x) _ _).mpr (C.accepted x)

def Answer (x : α) (r : Report) :=
  r ≠ (C.start x).report (C.data x).S.board (C.bits x) ∧
  ∃ d b, d.Valid (C.data x).S.board ∧ (C.data x).Accept d b ∧
    r = d.report (C.data x).S.board b

theorem answer_iff (x : α) (r : Report) : C.plan.Answer x r ↔ C.Answer x r := by
  unfold Plan.Answer Answer
  apply and_congr_right
  intro _
  apply exists_congr; intro d
  apply exists_congr; intro b
  apply and_congr_right; intro _
  exact and_congr ((C.data x).accept_iff (C.placed x) d b) Iff.rfl

structure Poly (enc : α ↪ List Bool) (C : Assembly α) : Prop where
  data : Collection.Poly enc C.data
  start : ComputableInPolyTime (fun x => ((C.start x).ring,(C.start x).slot)) enc encPair
  bits : ComputableInPolyTime (fun z : α × ℕ => C.bits z.1 z.2) (encProd enc encNat) encBool

theorem efficient (h : C.Poly enc) : C.plan.Poly enc :=
  ⟨h.data.shape,h.data.emitted,h.data.bridges,h.start,h.bits⟩

def Search (x : α) (w : List Bool) := ∃ r, C.Answer x r ∧ w = encReport r

theorem reduction (h : C.Poly enc) : SearchReducible enc encSMITH C.Search SMITH_odd := by
  have he : C.Search = C.plan.Search := by
    funext x w
    simp only [Plan.Search, Search,answer_iff]
  rw [he]
  exact C.plan.reduction (C.efficient h)

end Assembly
end SmithOdd.Hub
