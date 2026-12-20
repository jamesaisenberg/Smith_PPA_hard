module
public import SmithOdd.ReadMarked

/-! Global composition with a generated selector. There is no physical
connectivity or physical emission cost hypothesis. -/
@[expose] public section
namespace SmithOdd.Undirected
open Cslib.Complexity Turing.MultiTapeTM Hub Pairing.Schedule Payload

structure Scheduled (z : Known) where
  n : ℕ
  initialPairs : Pairing.Wiring
  domain : ℕ → Prop
  routes : Table
  addresses : Address
  events : List Pairing.Schedule.Event
  schedule : Pairing.Schedule.Plan n initialPairs domain routes addresses events
  memory : Memory
  bank : (ℕ → Bool) → Bank
  check : Pairing.Schedule.Event
  slot : ℕ
  only : UniqueExit events addresses routes memory slot check
  trace : CircuitCode
  selector : ReadPlan memory
  room : ∀ v : Name, v.length = z.val.1 → (word trace v).length < memory.children.length
  regular : ∀ b, Regular selector.y schedule memory b (bank b)
  boundaries : ∀ b, Boundaries z.val memory.children trace b
    (judge addresses (bank b)) routes check
  marked : selector.Marked routes addresses events

namespace Scheduled
variable {z : Known} (G : Scheduled z)

def assemble : Construction z where
  n := G.n
  initialPairs := G.initialPairs
  domain := G.domain
  routes := G.routes
  addresses := G.addresses
  events := G.events
  schedule := G.schedule
  memory := G.memory
  bank := G.bank
  check := G.check
  slot := G.slot
  only := G.only
  trace := G.trace
  ring := G.selector.chain.ring
  site := G.selector.site
  room := G.room
  regular := G.regular
  boundaries := G.boundaries
  response := G.selector.chain.response
  passive := G.selector.passive
  active := by
    have h := G.regular (fun _ => false)
    exact ReadPlan.active (G.selector.marked_shows G.schedule h.root h.line G.marked)

variable (F : ∀ z : Known, Scheduled z)

def compiler := Construction.compiler (fun z => (F z).assemble)

theorem correct : (compiler F).Correct :=
  Construction.correct (fun z => (F z).assemble)

structure Poly : Prop where
  selector : ReadPlan.Poly encKnown (M := fun z => (F z).memory) (fun z => (F z).selector)
  trace : ComputableInPolyTime (fun z => (F z).trace) encKnown Cslib.Circuits.Boolean.encCode
  slot : ComputableInPolyTime (fun z => (F z).slot) encKnown encNat

theorem poly (h : Poly F) : (compiler F).Poly where
  shape := h.selector.shape
  wires := h.selector.wires
  bridges := h.selector.bridges
  trace := h.trace
  child := h.selector.index
  tip := ReadPlan.Poly.tip (enc := encKnown) (P := fun z => (F z).selector)
  slot := h.slot

theorem reduction (h : Poly F) :
    SearchReducible encLeaf encSMITH Leaf SMITH_odd :=
  RawCompiler.reduction (correct F) (poly F h)

theorem hardness (h : Poly F) : PPAHardnessGoal :=
  RawCompiler.hardness (correct F) (poly F h)

end Scheduled
end SmithOdd.Undirected
