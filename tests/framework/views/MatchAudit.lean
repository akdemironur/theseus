import MatchQueue
import MatchUnique
import tests.framework.AuditParts
import tests.framework.invoke.Check

/-! Fix the two method types and all four public results independently.
    Check every arm in isolation before auditing the module payloads. -/
namespace Theseus.Tests.MatchAudit
open Lean Library Logic Framework Framework.Refinement

#cpp_expect MatchQueue.provider : ∀ {p}, Header.Linked Queue.library p → MatchQueue.Body p Wrapped.view
#cpp_expect MatchUnique.provider : ∀ {p}, Header.Linked Unique.library p → MatchUnique.Primitive p Unique.concrete
#cpp_expect MatchQueue.callA : ∀ {V}, MatchQueue.Other Queue.clientA V → Queue.Pop Queue.clientA V →
  VerifiedMain Queue.clientA (· = 0) (fun _ => False)
#cpp_expect MatchQueue.callB : ∀ {V}, MatchQueue.Other Queue.clientB V → Queue.Pop Queue.clientB V →
  VerifiedMain Queue.clientB (· = 20) (fun _ => False)
#cpp_expect MatchUnique.openB : ∀ {V}, Unique.Spec Unique.programB V → Automatic.Complete Unique.programB 20
#cpp_expect MatchUnique.openC : ∀ {V}, Unique.Spec Unique.interleaved V → Automatic.Complete Unique.interleaved 47

#cpp_expect MatchQueue.direct : ∀ {p : Program} {V : Queue.View}, MatchQueue.Body p V → Queue.Pop p V
#cpp_expect MatchQueue.matcher : ∀ {p : Program} {V : Queue.View}, MatchQueue.Body p V → Queue.Pop p V
#cpp_expect MatchQueue.adapter : ∀ {p : Program} {V : Queue.View}, MatchQueue.Body p V → Queue.Pop p V
#cpp_expect MatchQueue.both : ∀ {p : Program} {V : Queue.View}, MatchQueue.Body p V → Queue.Pop p V

#cpp_expect MatchQueue.directA : VerifiedMain Queue.clientA (· = 0) (fun _ => False)
#cpp_expect MatchQueue.matcherA : VerifiedMain Queue.clientA (· = 0) (fun _ => False)
#cpp_expect MatchQueue.adapterA : VerifiedMain Queue.clientA (· = 0) (fun _ => False)
#cpp_expect MatchQueue.bothA : VerifiedMain Queue.clientA (· = 0) (fun _ => False)

#cpp_expect MatchQueue.directB : VerifiedMain Queue.clientB (· = 20) (fun _ => False)
#cpp_expect MatchQueue.matcherB : VerifiedMain Queue.clientB (· = 20) (fun _ => False)
#cpp_expect MatchQueue.adapterB : VerifiedMain Queue.clientB (· = 20) (fun _ => False)
#cpp_expect MatchQueue.bothB : VerifiedMain Queue.clientB (· = 20) (fun _ => False)

#cpp_expect MatchUnique.direct : ∀ {p : Program} {V : Unique.View}, MatchUnique.Primitive p V → Unique.Assign p V
#cpp_expect MatchUnique.matcher : ∀ {p : Program} {V : Unique.View}, MatchUnique.Primitive p V → Unique.Assign p V
#cpp_expect MatchUnique.adapter : ∀ {p : Program} {V : Unique.View}, MatchUnique.Primitive p V → Unique.Assign p V
#cpp_expect MatchUnique.both : ∀ {p : Program} {V : Unique.View}, MatchUnique.Primitive p V → Unique.Assign p V

#cpp_expect MatchUnique.directB : Automatic.Complete Unique.programB 20
#cpp_expect MatchUnique.matcherB : Automatic.Complete Unique.programB 20
#cpp_expect MatchUnique.adapterB : Automatic.Complete Unique.programB 20
#cpp_expect MatchUnique.bothB : Automatic.Complete Unique.programB 20

#cpp_expect MatchUnique.directC : Automatic.Complete Unique.interleaved 47
#cpp_expect MatchUnique.matcherC : Automatic.Complete Unique.interleaved 47
#cpp_expect MatchUnique.adapterC : Automatic.Complete Unique.interleaved 47
#cpp_expect MatchUnique.bothC : Automatic.Complete Unique.interleaved 47

/-- error: changed endpoint Theseus.Tests.MatchQueue.bothA -/
#guard_msgs in
#cpp_expect MatchQueue.bothA : VerifiedMain Queue.clientA (· = 20) (fun _ => False)

/-- error: changed endpoint Theseus.Tests.MatchUnique.bothC -/
#guard_msgs in
#cpp_expect MatchUnique.bothC : Automatic.Complete Unique.interleaved 20

private def arms : List Name := [`direct, `matcher, `adapter, `both]

/-- The matcher and adapter vary independently. A disabled adapter must
    also exclude its synthesis theorem. Block siblings in both layers. -/
private def checkArms (env : Environment) (family manual planned : Name)
    (adapters common forbidden : List Name) (links : List (String × List Name)) : CoreM Unit := do
  let adapted := adapters ++ [``Operation.check, ``Operation.Checked.synthesize]
  let methods := arms.map (family ++ ·)
  let results := links.flatMap fun (suffix,_) =>
    arms.map (fun arm => family ++ Name.mkSimple (arm.toString ++ suffix))
  for arm in arms do
    let chosen := family ++ arm
    let matched := arm == `matcher || arm == `both
    let via := arm == `adapter || arm == `both
    let required := (if matched then [planned, ``Take.pair] else [manual]) ++
      (if via then adapted else [])
    let excluded := forbidden ++ methods.erase chosen ++ (if matched then [manual] else [planned]) ++
      (if via then [] else adapted)
    let unplanned := if matched then [] else [``Take.pair]
    checkPass env [chosen] (excluded ++ results ++ unplanned ++ [family ++ `provider]) required
    for (suffix, deps) in links do
      let result := family ++ Name.mkSimple (arm.toString ++ suffix)
      checkPass env [result] (excluded ++ results.erase result)
        ([chosen, family ++ `provider, family ++ `other, family ++ `install] ++ required ++ common ++ deps)

set_option maxHeartbeats 6000000
run_meta do
  let env ← getEnv
  let forbid := [``Queue.pop_spec, ``Queue.pop_certified, ``Queue.certified, ``Queue.implementation,
    `Theseus.Library.Queue.ClientA.caller, `Theseus.Library.Queue.ClientB.caller,
    `Theseus.Tests.MatchUnique, `Theseus.Tests.RefineUnique]
  let deps := [``MatchQueue.paths, ``MatchQueue.sequential, ``Queue.pop_empty, ``Queue.pop_success,
    ``Queue.pop_update, ``Queue.Client.verify]
  checkArms env `Theseus.Tests.MatchQueue ``MatchQueue.byHand ``MatchQueue.planned
    [``RefineQueue.popRule, ``RefineQueue.checkPop, ``RefineQueue.popPlan] deps forbid
    [("A", [``MatchQueue.callA, ``Queue.clientA, ``Queue.linkA]),
     ("B", [``MatchQueue.callB, ``Queue.clientB, ``Queue.linkB])]
  for root in [``MatchQueue.callA, ``MatchQueue.callB] do
    checkPass env [root] (forbid ++ [``MatchQueue.provider, ``MatchQueue.other, ``Queue.pop_update])
      [``Queue.Client.verify, ``Queue.Client.perform, ``Queue.Spec.pop, ``MatchQueue.install]

run_meta do
  let env ← getEnv
  let forbid := [``Unique.assign_spec, ``Unique.implementation, `Theseus.Applications.Owner.implementation,
    `Theseus.Applications.Owning.callerB, `Theseus.Applications.Owning.alternate,
    `Theseus.Tests.MatchQueue, `Theseus.Tests.RefineQueue]
  let deps := [``MatchUnique.assemble, ``Take.rule, ``Unique.assign, ``Unique.assign_ready,
    ``Unique.assign_post, ``Unique.handle.move, ``Unique.asset.apart]
  checkArms env `Theseus.Tests.MatchUnique ``MatchUnique.gatherManual ``MatchUnique.gatherMatched
    [``RefineUnique.transferRule, ``RefineUnique.checkTransfer, ``RefineUnique.movePlan] deps forbid
    [("B", [``MatchUnique.callB, ``MatchUnique.openB, ``Unique.programB, ``Unique.linkB]),
     ("C", [``MatchUnique.callC, ``MatchUnique.openC, ``Unique.interleaved, ``MatchUnique.linkC])]
  for root in [``MatchUnique.openB, ``MatchUnique.openC] do
    checkPass env [root] (forbid ++ [``MatchUnique.provider, ``MatchUnique.other, ``Unique.assign])
      [``Unique.Spec, ``Unique.Assign, ``Unique.Spec.assign, ``Applications.Owning.assign]

run_meta do
  checkParts (← getEnv) [`MatchQueue, `MatchUnique] [``Queue.pop_spec, ``Unique.assign_spec]
    [``MatchQueue.wrongAdapter, ``MatchQueue.missingPermission,
     ``MatchUnique.wrongAdapter, ``MatchUnique.missingPermission]

end Theseus.Tests.MatchAudit
