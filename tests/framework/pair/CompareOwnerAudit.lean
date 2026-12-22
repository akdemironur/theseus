import CompareOwnerResults
import tests.framework.AuditParts

/-! Compare the two method records before supplying the common startup.
    Startup still uses the header link for the constructor in both arms. -/
namespace Owner.Baseline
open Lean Theseus Logic Framework Tests Client Provider
set_option maxHeartbeats 18000000

run_meta do
  for (a,b) in [(``Install.transferOps,``transferOps),(``Install.recoverOps,``recoverOps),
      (``Install.transferred,``transferred),(``Install.recovered,``recovered),
      (``transferD,``transferM),(``recoverD,``recoverM)] do
    unless ← Meta.isDefEq (← getConstInfo a).type (← getConstInfo b).type do
      throwError "different targets for {a} and {b}"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let exec := [`Owner.Reachable,``Library.Execution.witness,`Theseus.run]
  let excluded := [``Install.transferVerified,``Install.recoverVerified,``Provider.spec,
    ``transferSafe,``recoverSafe,``transferTrace,``recoverTrace]
  let publicOnly := [`Owner.Native,`Owner.Provider,`Owner.Install,`Owner.Baseline,
    `Owner.Move,``Pair.b,``Pair.clientTransferB,``Pair.clientRecoverB]
  checkPass env [``Client.transferMain,``Recovery.run] (exec ++ publicOnly)
    [``consume,``Use.reset,``Use.destroy,``Recovery.retry]
  let methods := [``Install.transferOps,``Install.recoverOps,``transferOps,``recoverOps]
  let links := [``Install.transferred,``Install.recovered,``transferred,``recovered]
  let byLink := [``Native.install,``Native.HeaderOps.ops,``Install.methods]
  let explicit := [``Realization,``realize,``Realization.resetSource,``Realization.send]
  let common := [``Pair.b,``Header.Linked,``Move.transferRule,``Move.selfRule,``getRule,
    ``Install.active,``resetIn,``destroyIn]
  let inspect := fun (target actual witness caller startup direct manual : Name)
      (rows : List (Name × Name × Name)) => do
    checkPass env [witness] [`Owner.Baseline,`Owner.Client,`Owner.Provider,`Owner.Install,``Pair.b]
      [target,``Library.Execution.witness]
    for (arm,link,result) in rows do
      let blocked := excluded ++ (methods.erase arm) ++ (links.erase link)
      let isManual := arm == manual
      let required := if isManual then explicit ++ [actual] else byLink
      let absent := if isManual then byLink ++ [direct] else explicit ++ [manual]
      checkPass env [arm] (exec ++ blocked ++ absent) (target :: common ++ required)
      checkPass env [link] (exec ++ blocked)
        [target,arm,caller,startup,``Install.declare,``Use.destroy]
      checkPass env [result] blocked [link,``finish,witness,``Pair.observe,``Complete.verified,
        ``Complete.observes,``VerifiedMain.normal,``VerifiedMain.only,``closed_post,``adequacy]
  inspect ``Pair.clientTransferB ``transfer ``Reachable.transfer ``Client.transferMain ``Install.singleStart
    ``Install.transferOps ``transferOps
    [(``Install.transferOps,``Install.transferred,``transferD),(``transferOps,``transferred,``transferM)]
  inspect ``Pair.clientRecoverB ``recover ``Reachable.recover ``Recovery.run ``Install.bothStart
    ``Install.recoverOps ``recoverOps
    [(``Install.recoverOps,``Install.recovered,``recoverD),(``recoverOps,``recovered,``recoverM)]
  checkParts env [`CompareOwnerManual] (exec ++ excluded ++ [``Install.methods]) [``realize,``recovered]
  checkParts env [`CompareObservable,`CompareOwnerResults] excluded [``transferD,``recoverM,``Pair.observe]
end Owner.Baseline
