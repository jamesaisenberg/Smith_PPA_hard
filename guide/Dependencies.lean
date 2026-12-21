import Lean
import Completeness
import RawStatement

open Lean

namespace StatementGuide

def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i]!
  | none => .anonymous

def refs (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo _ => #[]
    | _ => #[])

def traverse (env : Environment) (tag : String) (roots : Array Name) : Lean.Elab.Command.CommandElabM (Array Name) := do
  let mut queue := roots.map fun n => (n, 0)
  let mut frontier := #[]
  let mut i := 0
  while i < queue.size do
    let (n, level) := queue[i]!
    i := i + 1
    let some ci := env.find? n | throwError "unknown declaration {n}"
    let kind ← match ci with
      | .defnInfo _ => pure "definition"
      | .thmInfo _ => pure "statement"
      | _ => pure "other"
    let mut seen : NameSet := {}
    let mut project := #[]
    let mut outside := #[]
    let mut more := refs ci
    if let .inductInfo info := ci then
      for ctor in info.ctors do
        if let some c := env.find? ctor then more := more ++ c.type.getUsedConstants
    for x in more do
      if seen.contains x then continue
      seen := seen.insert x
      let mod := owner env x
      if mod.isAnonymous then throwError "no module for {x}"
      if (`SmithOdd).isPrefixOf mod || (`SmithOdd).isPrefixOf x || (`SmithReduction).isPrefixOf x || mod == `RawStatement then
        project := project.push x.toString
        unless tag == "frontier" || queue.any (fun entry => entry.1 == x) do
          queue := queue.push (x, level + 1)
      else
        if (`CslibFrontier).isPrefixOf mod && !frontier.contains x then
          frontier := frontier.push x
        outside := outside.push (x.toString ++ "@" ++ mod.toString)
    let range ← findDeclarationRanges? n
    let lines := range.map fun r => [r.range.pos.line,r.range.endPos.line]
    IO.println <| (Json.mkObj [
      ("lines", toJson lines), ("pass", toJson tag), ("depth", toJson level), ("name", toJson n.toString),
      ("module", toJson (owner env n).toString), ("kind", toJson kind),
      ("project", toJson project), ("external", toJson outside)]).compress

  return frontier

run_cmd do
  let env ← getEnv
  let roots := #[``SmithOdd.list_corollary, ``SmithOdd.SMITH_odd_ppaComplete,
    ``SmithOdd.StrictHubs.ppaComplete, ``SmithOdd.TwoHubs.ppaComplete,
    ``SmithOdd.Short.Geometry.main, ``SmithReduction.leaf_to_odd_smith,
    ``SmithOdd.Short.Geometry.leaf_reduces, ``SmithOdd.Rotate.to_circuit_leaf,
    ``SmithOdd.another_tour, ``SmithOdd.Rotate.reduction,
    ``SmithOdd.Rotate.answer, ``SmithOdd.Rotate.parity,
    ``SmithOdd.Short.otherPathHard, ``SmithOdd.Short.path_exact,
    ``SmithOdd.Short.Geometry.graph_exact, ``SmithOdd.Short.Geometry.marked_equiv,
    ``SmithOdd.Short.Geometry.doubled_equiv, ``SmithOdd.Short.Geometry.full_test,
    ``SmithOdd.Short.Geometry.openings, ``SmithOdd.Short.Geometry.decode_ok,
    ``SmithOdd.Rotate.A_cost, ``SmithOdd.Rotate.B_cost,
    ``SmithOdd.SMITH_odd_mem_PPA, ``SmithOdd.Short.Geometry.ppaHard,
    ``SmithOdd.Plain.check_iff, ``SmithOdd.Plain.bound,
    ``SmithOdd.Short.Geometry.counts, ``SmithOdd.Short.Geometry.degrees,
    ``SmithOdd.Short.Geometry.unbounded, ``SmithOdd.Rotate.odd_iff,
    ``SmithOdd.Rotate.canonical, ``SmithOdd.Short.Geometry.size_formula,
    ``SmithOdd.Short.Geometry.commands_eq]
  let front ← traverse env "project" roots
  let _ ← traverse env "frontier" (front.qsort fun a b => a.toString < b.toString)
  for n in roots do
    let deps ← collectAxioms n
    for dep in deps do
      unless dep ∈ [`propext,`Classical.choice,`Quot.sound] do throwError "unexpected axiom {dep}"
    logInfo m!"{n} depends on {deps}"

end StatementGuide
