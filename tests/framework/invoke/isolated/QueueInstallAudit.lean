import tests.framework.invoke.isolated.LinkQueue
import tests.framework.invoke.isolated.ConsumerCheck

namespace InvokeCases.Isolated
open Theseus Theseus.Logic
open Theseus.Library.Queue

#cpp_result Queue (library,clientA,0,pushName)
#cpp_expect Queue.caller : ∀ {V}, Spec clientA V → VerifiedMain clientA (· = 0) (fun _ => False)
#cpp_expect Queue.installed : CertifiedSpec clientA concrete

set_option maxHeartbeats 12000000 in
run_meta do
  check `tests.framework.invoke.isolated.IsolatedQueue `tests.framework.invoke.isolated.LinkQueue
    `tests.framework.invoke.Queue `tests.framework.invoke.CircularView `InvokeCases.Queue `InvokeCases.Isolated.Queue
    [`Theseus.Applications.QueuePublic, `Theseus.Library.Queue.A]
    [`Theseus.Library.Queue.Public, `Theseus.Library.Queue.Automatic, `Theseus.Library.Queue.Contract,
     `Theseus.Library.QueueAPI, `Theseus.Library.Queue.ClientArray, `Theseus.Library.Reverse.ClientArray,
     `Theseus.Library.ScalarExit, `Theseus.Library.Dynamic.Storage]
    [``Library.Queue.clientA, ``Library.Queue.Spec, ``Applications.Bounded.expose]
    [`Theseus.Applications.Bounded.implementation, `Theseus.Applications.Bounded.push,
     `Theseus.Applications.Bounded.callerA, `Theseus.Library.Queue.witnessA]
    [``Applications.Bounded.construct, ``Applications.Bounded.pop, ``Applications.Bounded.destroy]

#print axioms Queue.caller
#print axioms Queue.installed
#print axioms Queue.verified
#print axioms Queue.safe
#print axioms Queue.outcome

end InvokeCases.Isolated
