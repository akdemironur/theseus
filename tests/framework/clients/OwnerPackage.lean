import OwnerResults
import tests.framework.PackageScope

namespace Owner.Package
open Lean Theseus Tests Logic Client

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPackage env [`B,`ClientTransferB,`ClientRecoverB,`OwnerPublic,`OwnerClient,
    `OwnerLifetime,`OwnerRecovery,`OwnerWitness,`OwnerDestroy,`Reset,`Replace,
    `OwnerTransfer,`OwnerProvider,`OwnerSingle,`OwnerInstall,`OwnerComplete,
    `OwnerSafety,`OwnerResults]
    [``Provider.spec,``transfer_walk,``recover_walk,``transfer_exact,``recover_exact,
     ``rejectForgottenRelease,``rejectUnreplaced,``Native.transferTail,``Native.recoverRefuses]
  let sources := [``Pair.clientTransferB,``Pair.clientRecoverB,``Pair.b]
  checkPass env [``Client.transferMain,``Recovery.run] (sources ++
    [`Owner.Move,`Owner.Provider,`Owner.Native,`Owner.Install,`Owner.Reachable])
    [``consume,``Use.reset,``Use.destroy,``Recovery.retry]
  checkPass env [``transferSafe,``recoverSafe] [`Owner.Reachable,``Library.Execution.witness]
    (sources ++ [``Install.declare,``Provider.resetIn,``Move.transferRule,``VerifiedMain.normal])
  checkPass env [``Reachable.transfer,``Reachable.recover]
    [`Owner.Client,`Owner.Provider,`Owner.Install,``Pair.b] [``Library.Execution.witness]

end Owner.Package
