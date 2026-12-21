import tests.framework.invoke.Check
import tests.framework.invoke.InstallQueue

namespace InvokeCases
open Lean Theseus Theseus.Logic Theseus.Library.Queue Theseus.Tests Theseus.Applications.Bounded

#cpp_result Queue (library,clientA,0,pushName)
#cpp_expect Queue.body : ∀ {p}, Header.Linked library p → PushWith Indexed.Certified p concrete
#cpp_expect Queue.caller : ∀ {V}, Spec clientA V → VerifiedMain clientA (· = 0) (fun _ => False)
#cpp_expect Queue.installed : CertifiedSpec clientA concrete

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [``implementation,``certified,``push,``accept,``full,`Theseus.Applications.Bounded.callerA,
    `Theseus.Library.Queue.witnessA,`Theseus.Library.Queue.exactA]
  Check.verify env `InvokeCases.Queue banned [``Queue.installed,``Queue.linked]
  checkModules env [`tests.framework.invoke.Queue,`tests.framework.invoke.CircularView,
    `tests.framework.invoke.InstallQueue] banned [``Queue.body,``Queue.safe]
  checkPass env [``Queue.caller] [``concrete,``circular,``push] []
  checkPass env [``Queue.body] [``clientA,``push,``Queue.witness]
    [``circular,``Framework.Invoke.Store.check]
  checkPass env [``Queue.installed] banned [``Queue.body,``construct,``Theseus.Applications.Bounded.pop,``destroy]

end InvokeCases
