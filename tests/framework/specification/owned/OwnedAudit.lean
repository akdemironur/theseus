import OwnedCorrect
import OwnedTotal
import OwnedLink
import UniqueWitness
import tests.framework.KernelDeps

namespace TransferCheck
open Theseus Framework Framework.SpecCheck Logic Library.Unique Applications

/-- The leak is permitted by the weaker contract, but does not occur.
    The feasible alternative has its own independently derived execution. -/
theorem distinction :
    unchecked.Allows start leak ∧ ¬unchecked.observe start leak ∧ ¬ source.Actual start leak ∧
    transfer.Allows start done ∧ transfer.observe start done ∧ source.Actual start done ∧
    ¬ retained.post start done := by
  exact ⟨missesLeak.1,missesLeak.2,noLeak,released.1,released.2.1,released.2.2,wrongInventory.2.2.2⟩

#print axioms distinction

open Lean Tests

private def imports (env : Environment) (src : Name) (blocked : List Name) : CoreM Unit := do
  let mut todo := [src]
  let mut seen : NameSet := {}
  while let current :: rest := todo do
    todo := rest
    if seen.contains current then continue
    seen := seen.insert current
    if blocked.any (·.isPrefixOf current) then
      throwError "unexpected dependency {current} in {src}"
    let some i := env.header.moduleNames.idxOf? current | throwError "unknown module {current}"
    for dep in env.header.moduleData[i]!.imports do todo := dep.module :: todo

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let witnesses := [`UniqueWitness,`Theseus.Library.Unique.Witness,`Theseus.Library.Execution]
  for src in [`OwnedProgram,`OwnedTotal,`OwnedCorrect,`OwnedLink] do imports env src witnesses
  for src in [`OwnedRelease,`OwnedCall] do
    imports env src (witnesses ++ [`Theseus.Applications,`Theseus.Library.Unique.ProgramA,
      `Theseus.Library.Unique.Library,`UniqueContract,`OwnedProgram])
  imports env `UniqueWitness [`OwnedProgram,`OwnedLink,`OwnedCorrect,`OwnedRelease,`Theseus.Applications]
  let independent := [``moved,``released,``historyA,``witnessA,``run,``initial_sound,`Theseus.Library.Execution]
  let tree := [``closed,``Cover.sound,``Cover.build,``successors_complete,``programA,``accepts]
  let history := [``allHistories,``Cover.Tree.every,``Cover.Tree.after] ++ tree
  for root in [``correct,``observed,``projected,``noLeak,``wrongOwner,``stillLive] do
    checkPass env [root] (`Theseus.Applications.Owner :: independent) history
  checkPass env [``terminates] independent (``Cover.Tree.finite :: tree)
  checkPass env [``Custody.inMove] (``closed :: independent)
    [``Custody.selected,``Custody.bound,``Custody.evaluate,``Occurrence.At.unique,
      ``Indexed.Invocation.nullary,``Custody.checked,``Custody.reveal,``Custody.keeps,
      ``Custody.tokens,``Custody.linked,``Owner.giveUp,``Owner.release,``linkA]
  checkPass env [``Custody.original,``Custody.noDisposal,``Custody.noSecondOwner] independent
    [``Custody.report,``Custody.Preserved,``asset.exclusive]
  checkPass env [``released,``wrongInventory] [``closed,``correct,`Theseus.Applications.Owner]
    [``historyA,``moved,``events,``entryA]
  checkPass env [``distinction] [] [``released,``missesLeak,``noLeak,``wrongInventory]

end TransferCheck
