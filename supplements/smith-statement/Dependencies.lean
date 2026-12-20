import Lean
import SmithOdd

/-!
Read the types of the roots and the types and bodies of reachable definitions.
Do not enter theorem proofs or declarations owned by another library.
Run from the lean/ directory of the Smith_PPA_hard repository.
-/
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

def traverse (env : Environment) (tag : String) (roots : Array Name) : Lean.Elab.Command.CommandElabM Unit := do
  let mut queue := roots.map fun n => (n, 0)
  let mut i := 0
  while i < queue.size do
    let (n, level) := queue[i]!
    i := i + 1
    let some ci := env.find? n | throwError "unknown declaration {n}"
    let kind ← match ci with
      | .defnInfo _ => pure "definition"
      | .thmInfo _ => pure "statement"
      | _ => throwError "inspect declaration {n} before expanding it"
    let mut seen : NameSet := {}
    let mut project := #[]
    let mut outside := #[]
    for x in refs ci do
      if seen.contains x then continue
      seen := seen.insert x
      let mod := owner env x
      if mod.isAnonymous then throwError "no module for {x}"
      if (`SmithOdd).isPrefixOf mod then
        project := project.push x.toString
        unless queue.any (fun entry => entry.1 == x) do
          queue := queue.push (x, level + 1)
      else
        outside := outside.push (x.toString ++ "@" ++ mod.toString)
    IO.println <| (Json.mkObj [
      ("pass", toJson tag), ("depth", toJson level), ("name", toJson n.toString),
      ("module", toJson (owner env n).toString), ("kind", toJson kind),
      ("project", toJson project), ("external", toJson outside)]).compress

run_cmd do
  let env ← getEnv
  traverse env "main" #[``SmithOdd.TwoHubs.all_instances_and_all_tours]
  traverse env "hardness" #[
    ``SmithOdd.SMITH_odd_ppaHard, ``SmithOdd.TwoHubs.ppaHard,
    ``SmithOdd.SMITH_odd_list_ppaHard, ``SmithOdd.TwoHubs.list_ppaHard]

end StatementGuide
