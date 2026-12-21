import PruneAudit
import TrialOwnerLaunch
import TrialOwnerExact
import TrialOwnerClientCompat

open Lean Theseus Theseus.Tests Theseus.Applications Owning

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  PruneAudit.order `cpp_ledger #[``Owning.provider]
  PruneAudit.order `cpp_operation #[``Owning.empty,``Owning.fresh,``Owning.move,``Owning.take,
    ``Owning.get,``Owning.read,``Owning.self,``Owning.assign,``Owning.resetNew,``Owning.resetNull]
  let env ← getEnv
  let witnesses := [``run,``initial_sound,`Theseus.Library.Execution,
    ``Library.Unique.historyA,``Library.Unique.historyB,``Library.Unique.witnessA,``Library.Unique.witnessB]
  checkPass env [``Owning.callerA,``Owning.callerB,``Owning.first,``Owning.second,``Owning.alternate]
    (``Owner.implementation :: witnesses)
    [``Owning.move,``Owning.take,``Owning.get,``Owning.read,``Owning.self,``Owning.assign,
     ``Owning.resetNew,``Owning.resetNull,``Owning.cleanup,``Owning.provider]
  checkPass env [``Launch.verifiedA,``Launch.verifiedB,``Owning.originalA,``Owning.originalB] witnesses
    [``Owner.implementation,``Owning.callerA,``Owning.callerB,``Library.Unique.linkA,``Library.Unique.linkB]
  checkPass env [``Library.Unique.historyA,``Library.Unique.historyB] [``Owner.implementation] [``run]
  checkPass env [``Owning.exactA,``Owning.exactB,``Owning.exactC] []
    [``Logic.VerifiedMain.only,``Owning.verifiedA,``Owning.verifiedB,``Owning.verifiedC,``Owning.reachable]
  PruneAudit.record env
