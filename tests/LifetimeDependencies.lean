import Theseus.ProofAudit
import Lean
import Theseus.LifetimeCommon
import Theseus.CoreLifetime
import Theseus.CoreValidator
import Theseus.RepairJoin
import Theseus.OwnedExample
import Theseus.FixtureLifetime
import Theseus.LifetimeOrder
import Theseus.RunTrace

/- Regression check on kernel declarations, including theorem proofs,
opaque bodies, helper lemmas, private declarations and constructor types.
This is a check for dependencies on specific implementations, not a
decision procedure for whether an arbitrary proof uses bounded search. -/
open Lean Theseus

open Theseus.ProofAudit (audit)

/-- Include all theorems in the general and symbolic modules. Select
by source module so that private helpers and reopened namespaces count. -/
private def proofRoots (select : String → Bool) : CoreM (List Name) := do
  let header := (← getEnv).header
  let mut names := []
  for mod in header.moduleNames, data in header.moduleData do
    if select mod.toString then
      for info in data.constants do
        if info.isTheorem then names := info.name :: names
  return names

set_option maxHeartbeats 10000000
run_cmd do
  let excluded := [``Theseus.run,``Theseus.traverse,``Theseus.explore,``Steps,
    ``RollbackTrace.record,``Lifetime.Single.fixed,``Lifetime.Safe,``CoreLife.ground,
    `Theseus.Fixture,`Theseus.CoreLife.Examples]
  let examples := [`Theseus.CoreLife.Repair,`Theseus.OwnedExample]
  let future := [``Theseus.Step,``Reaches,``Ledger.Walk,``RollbackTrace.Walk,
    ``CoreLife.SafeCut,``CoreLife.Stable,``CoreLife.Closed.terminates]
  Lean.Elab.Command.liftCoreM do
    audit "Admission" [``CoreLife.Accepted] (excluded ++ examples ++ future ++ [``CoreLife.Invariant])
      [``CoreLife.screen,``CoreLife.Local,``CoreLife.Assertion,``CoreLife.outgoing,
       ``Owned.forest,``Owned.rosters,``Owned.frame,``Owned.layout,``Ledger.update]
    audit "Invariant" [``CoreLife.Invariant]
      (excluded ++ examples ++ future ++ [``CoreLife.Accepted,``CoreLife.Local,``CoreLife.Assertion])
      [``Ledger.replay,``Ledger.Chronological,``Owned.Forest]
    let symbolic (m : String) := m.startsWith "Theseus.Repair" || m.startsWith "Theseus.OwnedExample"
    let general ← proofRoots fun m =>
      (m.startsWith "Theseus.Ledger" || m.startsWith "Theseus.Core" || m.startsWith "Theseus.Owned") &&
      !symbolic m && !["Theseus.CoreExamples","Theseus.CoreRejection","Theseus.CoreGround"].contains m
    audit "Interval results" [``CoreLife.lifetime_guarantees]
      [``Ledger.replay_root_cleanup,``Ledger.replay_drain,``Ledger.replay_build]
      [``Ledger.replay_ordered,``Ledger.replay_since_registration,``Ledger.replay_to_exit]
    audit "General proofs" general (excluded ++ examples)
      [``successors_complete,``CoreLife.prefix_safety,``CoreLife.Closed.terminates,
       ``CoreLife.lifetime_guarantees,``CoreLife.Accepted.saved,``CoreLife.Accepted.explicit_protocol,
       ``CoreLife.Accepted.normal_cleanup,``CoreLife.Accepted.fold_frames,``Owned.Roster.complete]
    audit "Symbolic applications" (← proofRoots symbolic) excluded
      [``CoreLife.Straight.join,``CoreLife.Region.fork,``CoreLife.To.thenRegion,
       ``CoreLife.Repair.Join.repeated_choices,``OwnedExample.outer_frame_at,``OwnedExample.local_catches,
       ``OwnedExample.exact]
    audit "Closed example control" [``Fixture.retry_verified] []
      [``CoreLife.ground,``Fixture.checks,``CoreLife.lifetime_safety]
