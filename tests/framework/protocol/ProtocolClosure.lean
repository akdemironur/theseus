import ProtocolMeasure
import ProtocolDeps
import tests.framework.AuditParts

namespace ProtocolCheck.Audit
open Lean Theseus Tests Framework

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let roots := [`Theseus.Framework.ProtocolCounters,`Theseus.Framework.ProtocolReplay,`Theseus.Framework.ProtocolIdentity,
    `Theseus.Framework.ProtocolCharge,`Theseus.Framework.ProtocolLoan,`Theseus.Framework.ProtocolStep,
    `Theseus.Framework.ProtocolSafety,`ProtocolOpen,`ProtocolLink,
    `ProtocolExamples,`ProtocolControls,`ProtocolWitness,
    `Theseus.Framework.ProtocolTotals,`ProtocolPaths,`ProtocolCompare,
    `ProtocolMeasure]
  checkParts (← getEnv) roots []
    [``Scalar.all,``Paths.queue,``QueueCheck.complete,``Protocol.Counters.generated,
     ``Protocol.Plan.step,``Protocol.agree,``Protocol.issue,``Compare.generated,``Compare.explicit]

end ProtocolCheck.Audit
