import tests.framework.KernelDeps
import QueueDescription
import ChainLink
import Unique
import Prefix
import RefineQueue
import RefineUnique

/-! Require both the generated structural facts and the provider
    proofs at the boundary. The independent chain link must not
    recover the old reverse case through a bundled dispatcher. -/
namespace Theseus.Tests.ViewsAudit
open Lean Framework Framework.Structural Framework.Refinement Library
set_option maxHeartbeats 6000000

#print axioms Operation.check
#print axioms Operation.Checked.synthesize
#print axioms Operation.Checked.escape
#print axioms Loan.use
#print axioms Loan.update
#print axioms RefineQueue.linked
#print axioms RefineQueue.noSynthesis
#print axioms RefineQueue.receiverConflict
#print axioms RefineQueue.sameBuffer
#print axioms RefineQueue.reclaim
#print axioms RefineUnique.linked
#print axioms RefineUnique.writeBack
#print axioms RefineUnique.oldHandle
#print axioms RefineUnique.noSecondOwner
#print axioms RefineUnique.unclosed
#print axioms Theseus.Library.Queue.linkA
#print axioms Theseus.Library.Queue.linkB
#print axioms Theseus.Library.Unique.linkA
#print axioms Theseus.Library.Unique.linkB

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let queue := [``QueueDescription.checked,``QueueDescription.generatedEq,
    ``QueueDescription.agrees,``QueueDescription.preserve,``Shape.Valid.preserve,
    ``Wrapped.representation_eq,``Queue.certified]
  checkPass env [``QueueDescription.callerA] [`Theseus.Tests.WrappedQueue,``Queue.clientB]
    (``Queue.clientA :: queue)
  checkPass env [``QueueDescription.callerB] [`Theseus.Tests.WrappedQueue,``Queue.clientA]
    (``Queue.clientB :: queue)
  let unique := [``UniqueDescription.checked,``UniqueDescription.generated_eq,
    ``UniqueDescription.registration,``Shape.Valid.preserve,``Unique.implementation]
  checkPass env [``UniqueDescription.callerA] [``Unique.programB] (``Unique.programA :: unique)
  checkPass env [``UniqueDescription.callerB] [``Unique.programA] (``Unique.programB :: unique)
  checkPass env [``UniqueDescription.movePair,``UniqueDescription.cleanup] []
    [``Description.table,``UniqueDescription.valid,``UniqueDescription.issued]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ban := [``ChainView.reverse,``ChainView.client,``Applications.Nodes.reverse,
    ``Applications.Nodes.invoke,``Applications.Nodes.implementation,
    ``IntList.invoke_spec,``IntList.implementation,``IntList.complete]
  let physical := [``ChainView.reverseDerived,``Applications.Nodes.reversePath,
    ``ChainView.recovered,``ChainView.assemble,``ChainView.turn,``ChainView.finish,
    ``ChainView.moveHead,``ChainView.redirect,``Segments.Shape.exchange]
  checkPass env [``ChainView.reverseDerived] ban physical
  checkPass env [``ChainDescription.client] ban
    ([``IntList.program,``IntList.Client.verify,``ChainDescription.checked,
      ``ChainDescription.frame,``ChainDescription.realization,``Nodes.materialize,
      ``Shape.Valid.preserve] ++ physical)
  checkPass env [``ChainDescription.formation] [] [``Nodes.compatible,``Nodes.admissible]
  checkPass env [``ChainDescription.reversal] ban
    [``ChainView.equalPayloads,``ChainDescription.original,``Nodes.materialize,``ChainView.recovered]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPass env [``Prefix.fill] [] [``Prefix.issue,``Prefix.extendFramed,``Shape.expose,
    ``ArraySite.extend,``ArraySite.divide,``Logic.Indexed.write]
  checkPass env [``Prefix.finalValid] [] [``Prefix.midValid,``ArraySite.extendValid,
    ``Shape.Valid.frame]
  let synth := [``Operation.check,``Operation.Checked.synthesize]
  checkPass env [``RefineQueue.linked] [`Theseus.Tests.RefineUnique]
    ([``RefineQueue.checkPop,``RefineQueue.checkCleanup,``Operation.Checked.escape,
      ``Queue.implementation] ++ synth)
  checkPass env [``RefineUnique.linked] [`Theseus.Tests.RefineQueue]
    ([``RefineUnique.checkTransfer,``RefineUnique.checkSelf,``Loan.use,
      ``Unique.implementation] ++ synth)
  checkPass env [``RefineUnique.writeBack] [] [``Loan.update,``Logic.Indexed.write]

end Theseus.Tests.ViewsAudit
