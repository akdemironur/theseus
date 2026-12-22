import tests.framework.invoke.isolated.LinkUnique
import tests.framework.invoke.isolated.ConsumerCheck

namespace InvokeCases.Isolated
open Theseus Theseus.Logic
open Theseus.Library.Unique Theseus.Applications.Owner

#cpp_result Unique (library,programB,20,releaseName)
#cpp_expect Unique.caller : ∀ {V}, Spec programB V → VerifiedMain programB (· = 20) (fun _ => False)
#cpp_expect Unique.installed : Spec programB representation

set_option maxHeartbeats 12000000 in
run_meta do
  check `tests.framework.invoke.isolated.IsolatedUnique `tests.framework.invoke.isolated.LinkUnique
    `tests.framework.invoke.Unique `tests.framework.invoke.PointerView `InvokeCases.Unique `InvokeCases.Isolated.Unique
    [`Theseus.Applications.OwnerRegistration, `Theseus.Library.Unique.ProgramB]
    [`Theseus.Applications.OwnerLedger, `Theseus.Applications.OwnerMethod,
     `Theseus.Applications.OwnerObserve, `Theseus.Applications.OwnerUpdate,
     `Theseus.Applications.OwnerDeclare, `Theseus.Applications.OwnerTransfer,
     `Theseus.Library.Catch, `Theseus.Library.Dynamic.Array, `Theseus.Library.Dynamic.Bounds,
     `Theseus.Library.Dynamic.Delete, `Theseus.Library.Dynamic.New, `Theseus.Library.Dynamic.Ownership,
     `Theseus.Library.Dynamic.Rollback, `Theseus.Library.Dynamic.Rules, `Theseus.Library.Dynamic.Storage,
     `Theseus.Library.Reverse.ClientArray, `Theseus.Library.Unique.Account,
     `Theseus.Library.Unique.Apply, `Theseus.Library.Unique.Asset, `Theseus.Library.Unique.Automatic,
     `Theseus.Library.Unique.Cleanup, `Theseus.Library.Unique.Construct, `Theseus.Library.Unique.Contract,
     `Theseus.Library.Unique.Declare, `Theseus.Library.Unique.Destroy, `Theseus.Library.Unique.Flow,
     `Theseus.Library.Unique.Leave, `Theseus.Library.Unique.Move, `Theseus.Library.Unique.Public,
     `Theseus.Library.Unique.Readopt, `Theseus.Library.Unique.Scope, `Theseus.Library.Unique.Spec,
     `Theseus.Library.Unique.Target]
    [``Library.Unique.programB, ``Library.Unique.Spec, ``Applications.Owning.provider,
     ``Applications.Owning.take]
    [`Theseus.Applications.Owner.implementation, `Theseus.Applications.Owner.giveUp,
     `Theseus.Applications.Owning.callerB, `Theseus.Library.Unique.witnessB]
    [``Applications.Owner.move, ``Applications.Owner.assign, ``Applications.Owner.destroy]

#print axioms Unique.caller
#print axioms Unique.installed
#print axioms Unique.verified
#print axioms Unique.safe
#print axioms Unique.outcome

end InvokeCases.Isolated
