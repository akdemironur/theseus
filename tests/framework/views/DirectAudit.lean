import DirectControls
import tests.framework.AuditModules
import Theseus.Library.Queue.Link
import Theseus.Library.Unique.Link
import QueueDescription
import Unique

/-! Prior installations are available only here as type references. Compare
    types in the kernel, then inspect proof syntax as well as dependencies.
    Proof irrelevance alone would not distinguish two installations. -/
namespace Theseus.Tests.DirectAudit
open Lean Library

private def readProof (env : Environment) (name : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.checked.get.find? name | throwError "missing theorem {name}"
  pure th

private def blocked : List Name :=
  [``Queue.implementation, ``Queue.certified, ``Queue.CertifiedSpec,
   ``Queue.verifiedA, ``Queue.verifiedB, ``Unique.implementation,
   ``Unique.verifiedA, ``Unique.verifiedB, ``Unique.completeA, ``Unique.completeB,
   `Theseus.Tests.WrappedQueue, `Theseus.Tests.QueueDescription, `Theseus.Tests.UniqueDescription,
   `Theseus.Tests.MatchQueue, `Theseus.Tests.MatchUnique, `Theseus.Applications]

private def verify (env : Environment) (root bridge consumer repaired : Name)
    (program other header view ctor : Name) (rules references : List Name) : CoreM Unit := do
  let endpoint ← readProof env root
  for prior in repaired :: references do
    unless Kernel.isDefEqGuarded env {} endpoint.type (← readProof env prior).type do
      throwError "{root} has a different type from {prior}"
  -- The only assembly is the final argument to the original caller.
  let adapter := (← readProof env bridge).value
  let n := rules.length
  let body := adapter.getLambdaBody
  let params := (List.range (n+3)).reverse.map mkBVar
  unless adapter.getNumHeadLambdas == n+3 && body.isAppOfArity consumer 4 &&
      body.getAppArgs.toList.take 3 == params.take 3 do
    throwError "wrong caller or arguments in {bridge}"
  let spec := body.appArg!.consumeMData
  unless spec.isAppOf ctor && spec.getAppArgs.toList == params.take 2 ++ params.drop 3 do
    throwError "expected each operation argument unchanged, in order in {bridge}"
  -- Here too each argument must be the individual theorem at this program.
  let link := endpoint.value.consumeMData
  unless link.isAppOfArity bridge (n+3) &&
      link.getAppArgs.toList.take 2 == [mkConst program, mkConst view] do
    throwError "wrong direct application in {root}"
  for arg in link.getAppArgs.toList.drop 3, rule in rules do
    let args := if rule == ``Queue.destroy_spec then [mkConst program]
                else [mkConst program, mkConst header]
    unless arg.consumeMData == mkAppN (mkConst rule) args.toArray do
      throwError "wrong method in {root}, expected {rule} at {program}"
  checkPass env [bridge] ([program, other, header, view] ++ rules ++ blocked) [consumer, ctor]
  let required := [program, header, view, bridge, consumer, ctor] ++ rules
  checkPass env [root] (`Theseus.Tests.DirectControls :: other :: blocked) required
  checkPass env [repaired] (root :: other :: blocked) required
  logInfo m!"checked {root} with {n} individual rules and {references.length} type references"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let queue := [``Queue.construct_spec, ``Queue.push_spec, ``Queue.pop_spec,
    ``Queue.size_spec, ``Queue.destroy_spec]
  let unique := [``Unique.empty_spec, ``Unique.adopt_spec, ``Unique.move_spec, ``Unique.get_spec,
    ``Unique.release_spec, ``Unique.reset_spec, ``Unique.assign_spec, ``Unique.self_spec,
    ``Unique.destroy_spec]
  verify env ``DirectQueue.verifiedA ``DirectQueue.callA ``Queue.ClientA.caller ``DirectControls.pop
    ``Queue.clientA ``Queue.clientB ``Queue.linkA ``Queue.concrete ``Queue.Spec.mk queue
    [``Queue.verifiedA, ``WrappedQueue.callerA, ``QueueDescription.callerA]
  verify env ``DirectQueue.verifiedB ``DirectQueue.callB ``Queue.ClientB.caller ``DirectControls.borrow
    ``Queue.clientB ``Queue.clientA ``Queue.linkB ``Queue.concrete ``Queue.Spec.mk queue
    [``Queue.verifiedB, ``WrappedQueue.callerB, ``QueueDescription.callerB]
  verify env ``DirectUnique.verifiedA ``DirectUnique.callA ``Unique.Client.callerA ``DirectControls.assign
    ``Unique.programA ``Unique.programB ``Unique.linkA ``Unique.concrete ``Unique.Spec.mk unique
    [``Unique.verifiedA, ``UniqueDescription.callerA]
  verify env ``DirectUnique.verifiedB ``DirectUnique.callB ``Unique.Client.callerB ``DirectControls.cleanup
    ``Unique.programB ``Unique.programA ``Unique.linkB ``Unique.concrete ``Unique.Spec.mk unique
    [``Unique.verifiedB, ``UniqueDescription.callerB]
  checkModules env [`DirectQueue, `DirectUnique, `DirectQueueLink, `DirectUniqueLink, `DirectControls]
    blocked (queue ++ unique)

end Theseus.Tests.DirectAudit
