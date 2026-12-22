import tests.framework.KernelDeps

/-! Inspect names available under the physical provider imports, including
    predecessors never reached through a positive proof. -/
namespace InvokeCases.Narrow
open Lean Theseus.Tests

private def old (queue : Bool) : List Name :=
  if queue then
    [`Theseus.Applications.Bounded.push, `Theseus.Applications.Bounded.full,
     `Theseus.Applications.Bounded.accept, `Theseus.Applications.Bounded.insert,
     `Theseus.Applications.Bounded.certified, `Theseus.Applications.Bounded.implementation,
     `Theseus.Applications.Bounded.callerA, `Theseus.Library.Queue.witnessA, `Theseus.Library.Queue.exactA]
  else
    [`Theseus.Applications.Owner.giveUp, `Theseus.Applications.Owner.implementation,
     `Theseus.Applications.Owning.callerB, `Theseus.Library.Unique.witnessB, `Theseus.Library.Unique.exactB]

def absent (queue : Bool) : CoreM Unit := do
  let env ← getEnv
  for name in old queue do
    if env.contains name then throwError "exposed predecessor {name}"

def installation (queue : Bool) : CoreM Unit := do
  absent queue
  let env ← getEnv
  let job := if queue then `InvokeCases.Queue else `InvokeCases.Unique
  let link := if queue then `InvokeCases.Isolated.Queue else `InvokeCases.Isolated.Unique
  let providers :=
    if queue then
      [`Theseus.Applications.Bounded.construct, `Theseus.Applications.Bounded.pop,
       `Theseus.Applications.Bounded.size, `Theseus.Applications.Bounded.destroy]
    else
      [`Theseus.Applications.Owner.empty, `Theseus.Applications.Owner.adopt, `Theseus.Applications.Owner.move,
       `Theseus.Applications.Owner.observe, `Theseus.Applications.Owner.replaceWith,
       `Theseus.Applications.Owner.assign, `Theseus.Applications.Owner.selfAssign,
       `Theseus.Applications.Owner.destroy]
  let generated :=
    if queue then [`InvokeCases.circular, `Theseus.Framework.Invoke.Store.check]
    else [`InvokeCases.pointerView, `Theseus.Framework.Invoke.Cell.commit]
  let low := `Theseus.Applications.Owner.release
  checkPass env [job ++ `body] ([low, job ++ `witness] ++ providers ++ old queue) generated
  checkPass env [link ++ `installed] (old queue) ([job ++ `body, job ++ `linked] ++ providers)
  if !queue then
    for sibling in [`Theseus.Applications.Owner.move, `Theseus.Applications.Owner.assign] do
      checkPass env [sibling] (old false) [low]
  logInfo m!"checked narrow {link}, generated body and {providers.length} providers"

end InvokeCases.Narrow
