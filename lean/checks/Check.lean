import Completeness
import RawStatement
import Lean

/-! Audit the published results in the environment loaded by this project.
The checks fail on an extra axiom (including sorryAx), on a missing declaration,
or on an accidental dependency on the earlier graph theorem. -/
open Lean

run_cmd do
  let env ← getEnv
  for mod in [`SmithOdd.TwoHubs, `SmithOdd.PPAHardness, `ScheduledTransport,
      `Challenge, `Solution] do
    if mod ∈ env.header.moduleNames then
      throwError "unexpected import {mod}"
  for old in [`SmithOdd.leaf_reduces_SMITH_odd, `SmithOdd.SMITH_odd_ppaHard,
      `SmithOdd.TwoHubs.all_instances_and_all_tours, `SmithOdd.TwoHubs.ppaHard] do
    if env.contains old then
      throwError "earlier theorem in environment: {old}"
  logInfo "Previous graph hardness theorems absent."
  for decl in [``SmithOdd.list_corollary, ``SmithOdd.Plain.ppaComplete,
      ``SmithOdd.StrictHubs.ppaComplete, ``SmithOdd.StrictHubs.plainComplete,
      ``SmithOdd.SMITH_odd_ppaComplete, ``SmithOdd.TwoHubs.ppaComplete,
      ``SmithOdd.SMITH_odd_mem_PPA, ``SmithOdd.another_tour, ``SmithOdd.Rotate.to_circuit_leaf,
      ``SmithOdd.Rotate.answer, ``SmithOdd.Rotate.parity, ``SmithOdd.Rotate.A_cost,
      ``SmithOdd.Rotate.B_cost, ``SmithOdd.Short.Geometry.main, ``SmithReduction.leaf_to_odd_smith,
      ``SmithOdd.Short.Geometry.ppaHard, ``SmithOdd.Short.Geometry.twoHubHard,
      ``SmithOdd.Short.Geometry.list_ppaHard, ``SmithOdd.SMITH_odd_mem_FNP,
      ``SmithOdd.Short.Geometry.doubled_equiv, ``SmithOdd.Double.Input.split_bijective,
      ``SmithOdd.Short.Geometry.graph_exact, ``SmithOdd.Short.Geometry.marked_equiv,
      ``SmithOdd.Short.Geometry.openings, ``SmithOdd.Short.Geometry.full_test,
      ``SmithOdd.Short.Geometry.counts, ``SmithOdd.Short.Geometry.unbounded,
      ``SmithOdd.Short.Geometry.build_cost, ``SmithOdd.Short.Geometry.decode_cost,
      ``SmithOdd.Short.Geometry.decode_ok] do
    let deps ← collectAxioms decl
    for dep in deps do
      unless dep ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError "{decl} depends on {dep}"
    logInfo m!"{decl} depends on {deps}"
