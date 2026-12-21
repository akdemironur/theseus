import ProjectedOpen
import BridgeResults
import Reject
import tests.framework.AuditModules

/-! Conjoin the moved site with the actual application and its
    incompatible edit. Keep the universal implication independent of
    both the existence proof and the negative example. -/
namespace ProjectedEdit
open Lean Theseus Theseus.Tests Theseus.Logic DerivedPair Combined.Native

set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

theorem moved :
    ab.advance.fn = Edited.current.fn ∧
    Edited.readSite ab.advance Edited.moved = some (Edited.fieldClient.field.id, Edited.place) ∧
    Edited.readSite ab.advance Edited.stale = none := by
  have eq : ab.advance.fn = Edited.current.fn := rfl
  exact ⟨eq,Edited.reselected.2.2.2.2.2.2.2.2.1,Edited.reselected.2.2.2.2.2.2.2.2.2.2.2⟩

theorem application :
    Owner.Client.Complete Pair.clientAB 7 19 (projected.history ab.b) ∧
    Edited.readSite ab.advance Edited.stale = none :=
  ⟨Consumer.installed,moved.2.2⟩

theorem incompatible :
    Pair.clientAB.funcs[19]? = Pair.badClientAB.funcs[19]? ∧
    ¬ Header.Linked Pair.ab Pair.badClientAB ∧
    ¬ VerifiedMain Pair.badClientAB (· = 7) (fun _ => False) :=
  ⟨Edited.fixedCaller.1,Edited.rejectIncompatible,Edited.refuted⟩

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``Pair.priorA,``Pair.badClientAB,``Library.Execution.witness,``Consumer.witness,
    `Combined.Reachable,`InvokeCases.CombinedAB,`Combined.Native.clientAB,`Combined.Install.completeAB]
  checkPass env [``application] blocked
    [``Consumer.caller,``Consumer.installed,``Edited.reselected,``Combined.Install.specAB,
     ``Accumulator.Client.Single.stepRun,``Accumulator.update,``Combined.Install.destroyAB,
     ``LinkedShift.destroy,``TransportSource.localB,``OwnerDestroy.Ready.runBody,
     ``Framework.Transport.method,``Pair.clientAB,``Pair.ab,``Pair.a,``Pair.b]
  checkPass env [``incompatible] [``Consumer.installed,``Bridge.traces]
    [``Edited.changedResult,``Pair.badClientAB,``Edited.fixedCaller,``Edited.rejectIncompatible]
  checkPass env [``Edited.rejectOldPrefix] [``Consumer.installed,``Consumer.witness]
    [``Pair.priorA,``Edited.movedPosition,``Pair.clientAB]

#print axioms moved
#print axioms application
#print axioms incompatible
#print axioms Edited.rejectOldPrefix

end ProjectedEdit
