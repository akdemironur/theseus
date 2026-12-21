import ChainCompareControls
import tests.framework.AuditParts

namespace Theseus.Tests.ChainCompare
open Lean Framework.Segments

/-- Compare to the type on the published declaration. Also pin the
entire application spine after contracting the implicit argument lambdas. -/
private def applied (env : Environment) (root old fn arg : Name) : CoreM Unit := do
  let .thmInfo proof ← getConstInfo root | throwError "missing theorem {root}"
  unless Kernel.isDefEqGuarded env {} proof.type (← getConstInfo old).type do
    throwError "changed public type {root} against {old}"
  let .app f x := proof.value.eta | throwError "missing application {root}"
  unless f.equal (mkConst fn) && x.eta.equal (mkConst arg) do
    throwError "unexpected specialization {root}"
  logInfo m!"{root} matches {old} by {fn} applied to {arg}"

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``AuxiliaryCases.generated,``AuxiliaryReverse.client,``AuxiliaryReverse.operation,
    ``AuxiliaryReverse.update,``AuxiliaryChecksum.replay,``AuxiliaryChecksum.exactPiece,
    ``AuxiliaryChecksum.divide,``AuxiliaryChecksum.restore,``AuxiliaryChecksum.client,
    ``ChainView.assemble,``ChainView.recovered,``ChainView.reverseDerived,``ChainView.client,
    ``Applications.Nodes.reverse,``Applications.Nodes.invoke,``Applications.Nodes.implementation,
    ``Library.IntList.verified,``Library.IntList.implementation,``Library.IntList.invoke_spec,
    `Theseus.Tests.AuxiliaryControls]
  let hand := [``carry,``byHand]
  let lib := [``asFold,``push,``byLibrary]
  let folds := [``List.foldl_hom,``List.foldl_flip_cons_eq_append']
  let control := [``middle,``strict,``rejectSpecialization,``stale,``ordered]
  checkPass env [``byLibrary] (old ++ control ++ hand ++ [``bySearch]) (lib ++ folds)
  checkPass env [``byHand] (old ++ control ++ lib ++ folds ++ [``bySearch])
    (hand ++ [``List.rec,``Shape.rows_append])
  checkPass env [``bySearch] (old ++ control ++ lib ++ hand ++ folds)
    [``List.rec,``AuxiliaryCases.relink.eq_2,``Shape.rows_append,
     ``List.reverse_cons,``List.append_assoc]
  let reversePath := [``realize,``update,``AuxiliaryReverse.accumulate,``AuxiliaryReverse.next,
    ``ChainView.turn,``ChainView.finish,``Applications.Nodes.reversePath]
  let splitPath := [``splitCall,``restore,``divide,``segment,``Shape.split,``Shape.append,
    ``AuxiliaryChecksum.piece,``AuxiliaryChecksum.splitResult,``InvariantList.invocation,
    ``InvariantList.traverse]
  for (law,op,main,split,other) in
      [(``byLibrary,``libraryOp,``libraryReverse,``libraryChecksum,hand ++ [``bySearch]),
       (``byHand,``manualOp,``manualReverse,``manualChecksum,lib ++ [``bySearch]),
       (``bySearch,``generatedOp,``generatedReverse,``generatedChecksum,lib ++ hand)] do
    let .thmInfo h ← getConstInfo law | throwError "missing law {law}"
    unless h.type.equal (mkConst ``Law) &&
        Kernel.isDefEqGuarded env {} h.type (← getConstInfo ``AuxiliaryChecksum.replay).type do
      throwError "different law {law}"
    applied env op ``AuxiliaryReverse.operation ``realize law
    applied env main ``AuxiliaryReverse.client ``caller op
    applied env split ``AuxiliaryChecksum.client ``splitCall law
    let blocked := old ++ control ++ other
    checkPass env [op] (blocked ++ [``splitCall,``caller]) (law :: reversePath)
    checkPass env [main] (blocked ++ [``splitCall,``InvariantList.invocation])
      ([op,law,``caller,``Library.IntList.Client.verify,``Library.IntList.linked] ++ reversePath)
    checkPass env [split] (blocked ++ [``caller,``realize,``AuxiliaryReverse.accumulate])
      (law :: splitPath)
  checkParts env [`ChainCompareLaw,`ChainCompareCaller] (old ++ hand ++ lib ++ [``bySearch])
    (reversePath ++ splitPath)
  checkParts env [`ChainCompareLibrary,`ChainCompareManual,`ChainCompareSearch,`ChainCompareRun]
    (old ++ control) [``libraryOp,``manualOp,``generatedOp,``libraryReverse,``manualReverse,
      ``generatedReverse,``libraryChecksum,``manualChecksum,``generatedChecksum]
  checkParts env [`ChainCompareControls] old (control ++ [``base,``step,``support,``repeatedChild])

end Theseus.Tests.ChainCompare
