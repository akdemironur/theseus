import BadOwnerReject
import tests.framework.KernelDeps

/-! Check each proof through its own executable, including hidden terms.
    The old header supplies the concrete view, field and method names.
    Its transfer proof and the positive client proofs are excluded. -/
namespace Owner.Bad
open Lean Theseus Theseus.Tests Theseus.Logic Theseus.Framework
set_option maxHeartbeats 6000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Pair.clientTransferB,``Pair.clientRecoverB]
  let providers := [`Owner.Move,`Owner.Native,`Owner.Install,`Owner.Provider,
    `Owner.Client,`OwnerDestroy,`OwnerReset]
  let raw := [``Pair.badTransferB,``Pair.badRecoverB]
  let seen := fun (program witness refusal : Name) => do
    let ban := providers ++ old ++ [``Pair.b,``Pair.badOwnerB] ++ raw.filter (· != program)
    checkPass env [witness] (``VerifiedMain :: ban) [program,``Library.Execution.witness]
    checkPass env [refusal] ban [witness,``contradicts,``VerifiedMain.only]
  seen ``Pair.badTransferB ``transferred ``transferRejected
  seen ``Pair.badRecoverB ``recovered ``recoveryRejected
  checkPass env [``exactEdit] (``Library.Execution.witness :: providers)
    ([``Pair.b,``Pair.badOwnerB,``finish,``replace] ++ old ++ raw)
  checkPass env [``stale] (``Library.Execution.witness :: providers)
    [``wrong,``Header.Linked,``original,``changed]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ban := [``Pair.clientTransferB,``Pair.clientRecoverB,``Provider.spec,
    ``Native.transfer,``Native.recover,``Move.transferRule,``Install.singleStart,
    ``Install.bothStart,``Install.transferred,``Install.recovered]
  let need := [``Pair.badOwnerB,``install,``Provider.getRule,``Provider.resetIn,
    ``Provider.destroyIn,``Install.declare,``Install.issue,``coverage,``Indexed.issue_checked,
    ``Client.Complete.verified,``Client.Start.run,``VerifiedMain.only,``Library.Execution.witness]
  checkPass env [``transferFalse] ([``Pair.badRecoverB,``Client.Recovery.run] ++ ban)
    ([``Pair.badTransferB,``linkedTransfer,``transferPath,``transferStart,
      ``Client.transferMain,``transferRejected] ++ need)
  checkPass env [``recoveryFalse] ([``Pair.badTransferB,``Client.transferMain] ++ ban)
    ([``Pair.badRecoverB,``linkedRecovery,``recoveryPath,``recoveryStart,``occupiedReceiver,
      ``Client.Recovery.run,``recoveryRejected] ++ need)
  checkPass env [``publicFailure] ban [``transferFalse,``recoveryFalse,``Spec]

end Owner.Bad
