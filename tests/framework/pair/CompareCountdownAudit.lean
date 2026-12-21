import CompareCountdownResults
import CompareCountdownControls
import tests.framework.AuditParts

/-! Require the same kernel targets and inspect the complete proof
    closures. The physical method proofs, constructors and old consumers
    are shared. Separate the simulation routes and the two witnesses. -/
namespace Accumulator.Comparison
open Lean Theseus Logic Framework Tests Client Client.Capacity
set_option maxHeartbeats 16000000

run_meta do
  for group in [[``direct,``manual,``matched],
      [``stepDirect,``stepManual,``stepMatched],[``refuseDirect,``refuseManual,``refuseMatched],
      [``stepD,``stepM,``stepG],[``refuseD,``refuseM,``refuseG]] do
    for name in group.tail do
      unless ← Meta.isDefEq (← getConstInfo group.head!).type (← getConstInfo name).type do
        throwError "different targets for {group.head!} and {name}"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for name in [`EqualResults,`EqualAudit,`AccumulatorResults] do
    if env.header.moduleNames.contains name then throwError "old results imported {name}"
  let old := [``Accumulator.advance,``Accumulator.update,``Accumulator.get,``Accumulator.spec,
    ``Equal.advanceRule,``Equal.getRule,``Equal.spec,``Equal.accepts,``Equal.reflects,
    ``stepComplete,``refuseComplete,``stepVerified,``refuseVerified,``stepSafe,``refuseSafe]
  let exec := [``stepWitness,``refuseWitness,``Library.Execution.witness,`Theseus.run]
  let blocked := old ++ exec
  let arms := [``direct,``manual,``matched]
  let generic := [``Methods,``Laws,``install,``selected,``device]
  let auto := [``row,``test,``search,``derive,``found,``sound,``candidates]
  let raw := [``Pair.equalA,``Equal.layout,``Equal.run,``Equal.observe,``Equal.update,
    ``Located.decrease,``methodBinary,``Indexed.write,``Indexed.Changes.write]
  checkParts env [`CompareCountdownRule,`CompareCountdownSearch]
    (blocked ++ [`Pair,`Accumulator.Equal,``concrete]) [``install,``derive,``found,``sound]
  checkParts env [`CompareCountdownPrivate,`CompareCountdownManual,`CompareCountdownDirect,
    `CompareCountdownMatch,`CompareCountdownLink] blocked (``choice :: arms)
  checkPass env [``direct] (blocked ++ generic ++ auto ++ [``manual,``matched,``record,``Equal.changed]) raw
  checkPass env [``manual] (blocked ++ auto ++ [``direct,``matched])
    (raw ++ generic ++ [``record,``Equal.changed,``Indexed.Rule.consequence])
  checkPass env [``matched] (blocked ++ [``direct,``manual,``record])
    (raw ++ generic ++ auto ++ [``Equal.changed,``Indexed.Rule.consequence])
  for name in [``Client.step,``Client.refuse] do
    checkPass env [name] (blocked ++ [`Pair,`Accumulator.Comparison,`Accumulator.Equal,``concrete])
      [``verify,``consume,``Spec.advance,``Spec.get,``Lifetime.declare,``Lifetime.leave,``Effects.total]
  let links := [``stepDirect,``stepManual,``stepMatched,``refuseDirect,``refuseManual,``refuseMatched]
  let inspect := fun (target other client consumer build life witness : Name)
      (rows : List (Name × Name × Name)) => do
    checkPass env [witness] (old ++ [`Accumulator.Comparison,``Pair.equalA,other,``VerifiedMain])
      [target,``Library.Execution.witness]
    for (arm,link,observed) in rows do
      let exclude := (arms.erase arm) ++ (links.erase link) ++ other :: old
      checkPass env [link] (exec ++ exclude)
        [arm,target,client,consumer,build,life,``Native.query,``Native.Checked.entry,
          ``initialized,``issue,``Indexed.issue_checked,``Single.leave,``Single.dispose,``Batch.retire]
      checkPass env [observed] exclude [link,``observe,witness,``Complete.verified,``VerifiedMain.normal,
        ``adequacy,``closed_post,``VerifiedMain.only]
  inspect ``Pair.equalStep ``Pair.equalRefuse ``stepOpen ``Client.step ``stepConstruct ``stepLifetime ``stepWitness
    [(``direct,``stepDirect,``stepD),(``manual,``stepManual,``stepM),(``matched,``stepMatched,``stepG)]
  inspect ``Pair.equalRefuse ``Pair.equalStep ``refuseOpen ``Client.refuse ``refuseConstruct ``refuseLifetime ``refuseWitness
    [(``direct,``refuseDirect,``refuseD),(``manual,``refuseManual,``refuseM),(``matched,``refuseMatched,``refuseG)]
  checkParts env [`CompareCountdownControls,`CompareCountdownResults] old
    [``narrower,``weaker,``strongerPre,``weakerPost,``drift,``footprint,``stale]
end Accumulator.Comparison
