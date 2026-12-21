import AuxiliaryTreeRun
import AuxiliaryTreeControls
import TreeLink
import tests.framework.AuditParts

namespace Theseus.Tests.AuxiliaryTreeAudit
open Lean Framework AuxiliaryTree

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (new, old) in [(``AuxiliaryTree.concat,``AuxiliaryTreeControls.manual),
      (``implementation,``TreeBody.implementation),(``implementation,``TreeBody.optIn),
      (``verified,``TreeLink.verified),(``verified,``TreeLink.inferred),
      (``only,``TreeLink.only),(``safe,``TreeLink.safe)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo new).type (← getConstInfo old).type do
      throwError "different statement {new} and {old}"
    logInfo m!"{new} matches {old}"
  let .thmInfo law ← getConstInfo ``AuxiliaryTree.concat | throwError "missing model equality"
  let mut witness := law.value
  for _ in [:4] do
    unless witness.isLambda do throwError "missing equality parameter"
    witness := witness.bindingBody!
  unless witness.isAppOfArity ``Tree.Shape.rec 6 do
    throwError "expected direct structural induction with two generalized parameters"
  let .thmInfo impl ← getConstInfo ``implementation | throwError "missing body proof"
  unless impl.value.eta.equal (mkApp (mkConst ``TreeBody.implementWith) (mkConst ``metric)) do
    throwError "expected direct metric specialization"
  let .thmInfo main ← getConstInfo ``verified | throwError "missing caller proof"
  unless main.value.isAppOf ``TreeCaller.caller &&
      main.value.appArg!.equal (mkApp2 (mkConst ``implementation) (mkConst ``TreeInput.program)
        (mkConst ``linked)) do
    throwError "expected direct public caller instantiation"
  let blocked := [`Theseus.Tests.TreeWitness,`Theseus.Tests.TreeDiagnostic,`Theseus.Tests.TreeLink,
    ``TreeBody.implementation,``TreeBody.optIn,``Tree.explicit,``Tree.automatic,``Tree.inferred,
    ``Tree.threshold,`Theseus.Framework.Auxiliary,`Theseus.Library.Execution,`Theseus.initial_sound]
  let off := `Theseus.Tests.AuxiliaryTreeControls :: blocked
  let algebra := [``Tree.Shape.rec,``emitVisits.eq_2,``List.cons_append,``List.append_assoc]
  let generated := [``AuxiliaryTree.concat,``agenda,``pop,``metric] ++ algebra
  let body := [``TreeBody.implementWith,``TreeBody.selected,``Buffer.implement,``Buffer.Runs.annotate,
    ``Tree.Valid.visit,``Tree.Located.read,``Tree.remove,``Tree.insert,``Tree.finish,``Tree.Measure.stop]
  let caller := [``TreeCaller.caller,``Buffer.Caller.Main.array,``Buffer.Caller.ClientPlan.call,
    ``Buffer.Caller.finish,``Buffer.Caller.cleanup,``Logic.Indexed.retire_array]
  checkPass env [``AuxiliaryTree.concat] off algebra
  checkPass env [``implementation] (`Theseus.Tests.TreeCaller :: off) (generated ++ body)
  checkPass env [``verified] off ([``implementation,``linked] ++ generated ++ body ++ caller)
  checkPass env [``only,``safe] off [``verified,``Logic.adequacy]
  checkPass env [``TreeLink.verified,``TreeLink.inferred]
    [`Theseus.Tests.AuxiliaryTree,`Theseus.Tests.AuxiliaryTreeControls]
    [``Tree.explicit,``Tree.automatic]
  checkPass env [``AuxiliaryTreeControls.manual] (``AuxiliaryTree.concat :: blocked) algebra
  checkPass env [``AuxiliaryTreeControls.replay] (``AuxiliaryTree.concat :: blocked)
    (``congrArg :: algebra)
  checkPass env [``AuxiliaryTreeControls.stable] (`Theseus.Framework.Tree :: blocked)
    [``AuxiliaryTreeControls.Pairing.rec,``AuxiliaryTreeControls.mark.eq_2,``List.append_assoc]
  checkPass env [``AuxiliaryTreeControls.reuse] (`Theseus.Framework.Tree :: blocked) [``List.reverse_cons]
  checkParts env [`Theseus.Framework.AuxiliaryBinary]
    [`Theseus.Tests,`Theseus.Framework.Tree] [``Auxiliary.normalize,``Auxiliary.publicRules]
  checkParts env [`AuxiliaryTree,`AuxiliaryTreeRun] off
    ([``implementation,``verified,``safe,``only] ++ generated ++ body ++ caller)
  checkParts env [`AuxiliaryTreeControls] (``AuxiliaryTree.concat :: blocked)
    [``AuxiliaryTreeControls.wrongOrder,``AuxiliaryTreeControls.noSiblingReuse,
     ``AuxiliaryTreeControls.manual,``AuxiliaryTreeControls.replay]
end Theseus.Tests.AuxiliaryTreeAudit
