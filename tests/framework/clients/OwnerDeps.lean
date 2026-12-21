import tests.framework.KernelDeps
import OwnerResults
import OwnerBindings

/-! Check transitive dependencies through proof terms. The open consumers
    do not see a native program, a field ID, a provider, or a run. Each
    executable result uses its own source and its checked constructors.
    Executions enter only at the final equivalences. -/
namespace Owner.Audit
open Lean Theseus Theseus.Tests Theseus.Logic Theseus.Framework
open Owner.Client
set_option maxHeartbeats 6000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let raw := [``Pair.clientTransferB,``Pair.clientRecoverB,``Pair.clientAB,``Pair.clientBA]
  let native := [``Pair.b,``Pair.ab,``Pair.ba] ++ raw
  let hidden := [`Owner.Move,`Owner.Provider,`Owner.Native,`Owner.Install,
    `OwnerDestroy,`OwnerReset,`Owner.Reachable,``Library.Execution.witness]
  let shared := [``send,``Test.enter,``Test.pass,``readValue,``Indexed.agreement,``View.borrow,
    ``Start.run,``close,``Use.destroy,``Ops.send,``Ops.read,``Reclaimed]
  checkPass env [``Client.transferMain] (`Owner.Client.Recovery :: native ++ hidden)
    ([``consume,``Empty.check,``Covers.changed] ++ shared)
  checkPass env [``Recovery.run] ([``consume,``Empty.check,``Client.transferMain] ++ native ++ hidden)
    ([``Recovery.clear,``Recovery.retry,``Recovery.replace,``Recovery.finish,
      ``Use.reset,``Covers.reset,``Covers.fresh,``Indexed.Invocation.unary_change] ++ shared)
  checkPass env [``Provider.spec] (raw ++ [``Pair.ab,``Pair.ba,``Library.Execution.witness,
      `Owner.Client,`Owner.Native,`Owner.Install])
    [``Pair.b,``Move.original,``Move.transferRule,``Move.selfTest,``Move.changed,``Move.update,
      ``Move.borrow,``Provider.get,``Provider.resetIn,``OwnerReset.Replace.liftReplacement,
      ``OwnerDestroy.destroyRule]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let raw := [``Pair.clientTransferB,``Pair.clientRecoverB,``Pair.clientAB,``Pair.clientBA]
  let noRun := [``Library.Execution.witness,`Owner.Reachable]
  let application := [``Pair.b,``Header.Linked,``Move.transferRule,``Provider.getRule,
    ``Provider.resetIn,``Provider.destroyIn,``Install.declare,``Destination.build,
    ``Indexed.issue_checked,``Start.run,``close]
  let standalone := fun (safe trace program opened startup : Name) => do
    let ban := noRun ++ [``Pair.ab,``Pair.ba] ++ raw.filter (· != program)
    let need := [program,opened,startup] ++ application
    checkPass env [safe] ban
      ([``Client.Complete.verified,``VerifiedMain.normal,``adequacy] ++ need)
    checkPass env [trace] ban ([``Client.Complete.observes,``closed_post] ++ need)
  standalone ``transferSafe ``transferTrace ``Pair.clientTransferB
    ``Client.transferMain ``Install.singleStart
  standalone ``recoverSafe ``recoverTrace ``Pair.clientRecoverB
    ``Recovery.run ``Install.bothStart
  let mixed := fun (root program header : Name) =>
    checkPass env [root] (noRun ++ raw.filter (· != program))
      [program,header,``Header.Linked,``Move.transferRule,``send,``Native.checked]
  mixed ``Native.mixedAB ``Pair.clientAB ``Pair.ab
  mixed ``Native.mixedBA ``Pair.clientBA ``Pair.ba

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let raw := [``Pair.clientTransferB,``Pair.clientRecoverB,``Pair.clientAB,``Pair.clientBA]
  let joined := fun (program verified trace witness exactResult observedResult : Name) => do
    let other := raw.filter (· != program)
    checkPass env [witness] ([`Owner.Client,`Owner.Provider,`Owner.Native,`Owner.Install,
        ``VerifiedMain,``Pair.b] ++ other) [program,``Library.Execution.witness]
    checkPass env [exactResult] other [verified,witness,``VerifiedMain.only]
    checkPass env [observedResult] other [trace,witness,``Logic.observed]
  joined ``Pair.clientTransferB ``Install.transferVerified ``transferTrace ``Reachable.transfer
    ``transfer_exact ``transfer_walk
  joined ``Pair.clientRecoverB ``Install.recoverVerified ``recoverTrace ``Reachable.recover
    ``recover_exact ``recover_walk

end Owner.Audit
