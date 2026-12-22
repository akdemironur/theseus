import ChecksumReplay
import ChecksumDispatch
import ChecksumDirect
import ChecksumEdgeControls
import tests.framework.AuditModules

/-! Audit the actual kernel terms. Independently compress the abstracted
proof back to the named parents, one at a time, by syntactic equality.
Proof irrelevance alone would say nothing about which argument was used. -/
namespace Theseus.Tests.ChecksumBridge.Audit
open Lean Framework Framework.Recurrence Templates PropagationCases

private def thm (env : Environment) (name : Name) : CoreM TheoremVal := do
  let some (.thmInfo proof) := env.checked.get.find? name | throwError "missing theorem {name}"
  return proof

private def collapse (env : Environment) : CoreM Unit := do
  let .lam _ _ term _ := (← thm env ``bridge).value | throwError "missing local premise"
  let mut cursor := term.instantiate1 (mkConst ``RecurrenceCases.checksumStep)
  for name in [``RecurrenceChecksum.pairUnderNode,``RecurrenceChecksum.body,
      ``Checksum.traverse,``Checksum.call] do
    let orig := (← thm env name).value
    if cursor.getUsedConstants.contains name then throwError "premature reference to {name}"
    cursor := cursor.replace fun e => if e.equal orig then some (mkConst name) else none
    unless cursor.getUsedConstants.contains name do throwError "cannot restore {name}"
  unless cursor.equal (← thm env ``Checksum.invocation).value do
    throwError "different invocation after restoring all four parent edges"

/-- Some automatically extracted side lemmas share the name prefix of a
  parent. Reject the exact parents everywhere and inventory those helpers. -/
private def exactEdges (env : Environment) (paths : List Name) : CoreM Unit := do
  let mut seen : NameSet := {}
  let mut todo := [``bridge,``Direct.fixed,``Direct.generated,``Dispatch.fixed,
    ``Dispatch.generated,``Replay.fixed,``Replay.generated]
  let mut extra := []
  while let n :: next := todo do
    todo := next
    if seen.contains n then continue
    seen := seen.insert n
    if paths.contains n then throwError "unabstracted parent via {n}"
    if paths.any (·.isPrefixOf n) then extra := n :: extra
    let some v := env.checked.get.find? n | throwError "missing dependency {n}"
    todo := v.type.getUsedConstants.toList ++ todo
    if let some b := v.value? (allowOpaque := true) then todo := b.getUsedConstants.toList ++ todo
    if let .inductInfo i := v then todo := i.ctors ++ todo
  -- These seven arithmetic and local side lemmas are shared by all arms.
  let expected := [``Checksum.call ++ `_proof_1_1,``Checksum.call ++ `_proof_1_2,
    ``Checksum.traverse ++ `_proof_1_1,``Checksum.traverse ++ `_proof_1_2,
    ``RecurrenceChecksum.pairUnderNode ++ `_proof_1_1,
    ``RecurrenceChecksum.pairUnderNode ++ `_proof_1_2,
    ``RecurrenceChecksum.pairUnderNode ++ `_proof_1_3]
  unless expected.length == extra.length && expected.all extra.contains do
    throwError "unexpected shared auxiliary declarations {extra}"
  for name in extra do discard <| thm env name
  logInfo m!"shared auxiliary declarations {extra}"

private def branch (env : Environment) (fixed auto entry step : Name) (swap : Bool) : CoreM Unit := do
  let c := mkApp (mkConst ``bridge) (mkConst entry)
  let cut := (← thm env entry).value
  if swap then
    let .lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ body _) _) _) _ := cut
      | throwError "missing reordered arguments"
    unless body == mkApp4 (mkConst step) (mkBVar 2) (mkBVar 3) (mkBVar 1) (mkBVar 0) do
      throwError "different local execution at {entry}"
  else
    unless cut.isConstOf step do throwError "unrecognized entry {entry}"
  let t ← thm env fixed
  let a ← thm env auto
  let method := mkConst ``Propagation.Method
  let goal := (← thm env ``RecurrenceChecksum.invocation).type
  unless Kernel.isDefEqGuarded env {} t.type goal &&
      Kernel.isDefEqGuarded env {} a.type (← mkArrow method goal) do
    throwError "actual invocation judgment changed at {fixed} or {auto}"
  let site := mkConst ``Loop.checksum
  unless t.value.eta == mkApp c (mkApp (mkConst ``direct) site) do
    throwError "unexpected fixed fact supplier at {fixed}"
  let .lam _ _ body _ := a.value | throwError "missing method at {auto}"
  unless body.eta == mkApp c (mkApp2 (mkConst ``inferred) site (mkBVar 0)) do
    throwError "unexpected inference at {auto} term {body}"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  collapse env
  let edges := [``RecurrenceChecksum.pairUnderNode,``RecurrenceChecksum.body,
    ``Checksum.traverse,``Checksum.call,``Checksum.invocation]
  exactEdges env edges
  let deny := [``RecurrenceChecksum.traverse,``RecurrenceChecksum.run,``RecurrenceChecksum.call,
    ``RecurrenceChecksum.invocation,``RecurrenceChecksum.framed,
    ``Checksum.template,``Checksum.automatic,`Theseus.Framework.ProofEdge,`Theseus.Tests.ChecksumBridge.Controls,
    `Theseus.Tests.InvariantList,`Theseus.Tests.PropagationChecksum,`Theseus.Tests.RecurrenceControls]
  let localOld := [``RecurrenceCases.checksumStep,``RecurrenceCases.checksumSafe,
    ``RecurrenceChecksum.Balance.extend]
  let generated := [``inferred,``Propagation.infer,``proposal,``PropagationCases.checked,
    ``success,``Propagation.accepted,``Propagation.Verified.init,``Propagation.Verified.step,
    ``Propagation.Verified.read]
  let manual := [``direct,``Propagation.Basis.start,``Propagation.Basis.move]
  let physical := [``RecurrenceSource.program,``VC.Plan.run,``Checksum.advance,``Checksum.retirement,
    ``Checksum.recover,``Facts.init,``Facts.step,``RecurrenceChecksum.keepTurn,
    ``RecurrenceChecksum.guard,``RecurrenceChecksum.pointers,``RecurrenceChecksum.prepare,
    ``RecurrenceActivation.close,``Library.IntList.representation.exchange,
    ``Logic.Indexed.Rule.inspect,``Logic.Indexed.Rule.lift]
  let cert := [`Theseus.Tests.ChecksumCertificate,``Pure.Linear.replay]
  let dyn := [`Theseus.Tests.DispatchChecksum]
  checkPass env [``bridge] (deny ++ localOld ++ cert ++ dyn ++ [``direct,``inferred]) physical
  checkModules env [`ProofEdge,`ChecksumEdgeControls] [] [``ProofEdge.build,``Controls.unused]
  checkModules env [`ChecksumBridge,`ChecksumDirect,`ChecksumReplay,`ChecksumDispatch] deny
    [``bridge,``Direct.step,``Replay.step,``Dispatch.step]
  for (fixed,auto,entry,step,swap,blocked,mechanisms) in [
      (``Direct.fixed,``Direct.generated,``Direct.step,``RecurrenceCases.checksumStep,false,
        cert ++ dyn,[``RecurrenceCases.checksumSafe]),
      (``Replay.fixed,``Replay.generated,``Replay.step,``ChecksumCertificate.executed,true,
        localOld ++ dyn,[``Pure.Linear.replay,``ChecksumCertificate.productBounds,
          ``ChecksumCertificate.countFits,``ChecksumCertificate.totalFits]),
      (``Dispatch.fixed,``Dispatch.generated,``Dispatch.step,``DispatchChecksum.executed,true,
        localOld ++ cert,[``DispatchChecksum.safe,``DispatchChecksum.formula])] do
    branch env fixed auto entry step swap
    let required := [``bridge,entry,step,``Bound.apply,``Slots.execute,``Slots.Live.tick,
      ``Slots.Live.add,``Pair.preserve] ++ mechanisms ++ physical
    checkPass env [fixed] (deny ++ blocked ++ generated) (required ++ manual)
    checkPass env [auto] (``direct :: deny ++ blocked) (required ++ generated)
    logInfo m!"verified {fixed} and {auto}"

#print axioms Direct.fixed
#print axioms Direct.generated
#print axioms Replay.fixed
#print axioms Replay.generated
#print axioms Dispatch.fixed
#print axioms Dispatch.generated

end Theseus.Tests.ChecksumBridge.Audit
