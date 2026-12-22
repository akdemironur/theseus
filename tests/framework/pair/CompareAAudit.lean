import CompareAResults
import tests.framework.AuditParts

/-! Inspect the methods, client applications and observed conclusions
    independently. Reject a mixed proof even if its final type agrees. -/
namespace Accumulator.Baseline
open Lean Theseus Logic Framework Tests Comparison Client
set_option maxHeartbeats 18000000

run_meta do
  for group in [[``Single.spec,``manual,``matched],
      [``Single.stepComplete,``stepManual,``stepMatched],
      [``Single.refuseComplete,``refuseManual,``refuseMatched],
      [``stepD,``stepM,``stepG],[``refuseD,``refuseM,``refuseG]] do
    for name in group.tail do
      unless ← Meta.isDefEq (← getConstInfo group.head!).type (← getConstInfo name).type do
        throwError "different targets for {group.head!} and {name}"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let arms := [``Single.spec,``manual,``matched]
  let links := [``Single.stepComplete,``Single.refuseComplete,``stepManual,``refuseManual,
    ``stepMatched,``refuseMatched]
  let forbid := [`Accumulator.Equal,``Accumulator.spec,``Pair.alternative,``Pair.clientStepAlternative,
    ``Pair.clientRefuseAlternative,``Single.stepVerified,``Single.refuseVerified]
  let exec := [``Reachable.stepA,``Reachable.refuseA,``Library.Execution.witness,`Theseus.run]
  let raw := [``Pair.a,``Single.stepRun,``Single.getRun,``Guarded.invoke,``update,``changed]
  let generic := [``selected,``device,``Methods,``Laws,``install,``Indexed.Rule.consequence]
  let auto := [``search,``test,``row,``candidates,``derive,``found,``sound]
  let standalone := forbid ++ exec ++ links
  checkPass env [``Single.spec] (standalone ++ [`Accumulator.Baseline,`Accumulator.Comparison]) raw
  let direct := [``Single.spec,``Single.advanceRule,``Single.getRule]
  checkPass env [``manual] (standalone ++ direct ++ auto ++ [``matched])
    (raw ++ generic ++ [``record])
  checkPass env [``matched] (standalone ++ direct ++ [``manual,``record]) (raw ++ generic ++ auto)
  checkParts env [`CompareAPrivate,`CompareAManual,`CompareAMatch] (forbid ++ exec ++ direct)
    [``selected,``record,``manual,``matched,``choice]
  let inspect := fun (target other client life witness : Name)
      (rows : List (Name × Name × Name)) => do
    checkPass env [witness] (forbid ++ [`Accumulator.Baseline,`Accumulator.Comparison,other,``Pair.a])
      [target,``Library.Execution.witness]
    for (arm,link,result) in rows do
      let exclude := forbid ++ other :: ((arms.erase arm) ++ (links.erase link))
      checkPass env [link] (exec ++ exclude)
        [arm,target,client,life,``Native.Checked.entry,``Header.Linked,``verify,``consume,
          ``Single.dispose,``Single.leave,``Batch.retire]
      checkPass env [result] exclude [link,``finish,witness,``Pair.observe,``Complete.verified,
        ``VerifiedMain.normal,``VerifiedMain.only,``closed_post,``adequacy]
  inspect ``Pair.clientStepA ``Pair.clientRefuseA ``Native.clientStepA ``Single.stepLifetime ``Reachable.stepA
    [(``Single.spec,``Single.stepComplete,``stepD),(``manual,``stepManual,``stepM),(``matched,``stepMatched,``stepG)]
  inspect ``Pair.clientRefuseA ``Pair.clientStepA ``Native.clientRefuseA ``Single.refuseLifetime ``Reachable.refuseA
    [(``Single.spec,``Single.refuseComplete,``refuseD),(``manual,``refuseManual,``refuseM),(``matched,``refuseMatched,``refuseG)]
  checkParts env [`CompareObservable,`CompareAResults] forbid [``stepD,``refuseG,``Pair.observe]
end Accumulator.Baseline
