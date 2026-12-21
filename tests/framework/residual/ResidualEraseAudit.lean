import ResidualEraseChecks
import tests.framework.AuditParts

namespace ResidualCases.Erase
open Lean Theseus Framework Framework.Buffer Framework.Residual Logic Logic.Indexed
open Theseus.Tests

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let routes := [``direct,``normalized,``specialized]
  let mains := [``directMain,``normalizedMain,``specializedMain]
  let blocked := [`CommandCost,`Theseus.run,`Theseus.initial_sound,`Theseus.Applications,`InvokeCases.Erase,
    `Erase.clearAll,`Theseus.Tests.InspectErase,`Theseus.Tests.EraseHelper,`Lean.ofReduceBool,
    `Lean.ofReduceNat,`Lean.trustCompiler,``Normalize.prepare,``Runs.loop,``Runs.annotate]
  let live := [``InvokeCases.erase,``target,``test,``evaluates,``Read.localVar,``Read.binary,
    ``Eval.binary,``To.wp,``To.choose,``Buffer.invoke,``Buffer.leave,``Frame.enter,``Frame.leave]
  let full := [``Buffer.implement,``wp_call2,``complete,``dispatch,``back,``commands,
    ``Invoke.suffix,``Invoke.Countdown.step,``writes,``Runs.decrease,``Eval.dec,``Frame.save,
    ``Runs.write,``Frame.write,``slice.update,``eval_subscript,``eval_assign,``To.leave,``Exec.skip,
    ``Frame.restore,``Frame.visible]
  let consumer := [``caller,``Caller.Main.array,``Caller.ClientPlan.call,``Caller.Pointer.add,
    ``Caller.Observe.cell,``slice.split,``slice.join,``Caller.finish,``Caller.cleanup,``retire_array]
  let interpretedSites := [``interpret,``interpreted,``directGuard,``directEnter]
  let specializedSites := [``specialize,``eraseRows,``eraseBuilt,``tableGuard,``tableEnter,
    ``applyGuard,``applyRow,``unfoldRow,``Residual.transition]
  let some (.thmInfo original) := env.checked.get.find? ``direct | throwError "missing direct proof"
  for op in routes, root in mains do
    let some (.thmInfo proof) := env.checked.get.find? op | throwError "missing {op}"
    unless proof.type.equal (mkConst ``Goal) do throwError "changed operation statement {op}"
    let active := op == ``specialized
    let avoid := blocked ++ (routes.erase op) ++ (if active then interpretedSites else specializedSites)
    let need := live ++ full ++ [``statement,``Revalidate.focus,``headSite,``bodySite] ++
      (if active then specializedSites else interpretedSites)
    checkPass env [op] (avoid ++ [``caller]) need
    checkPass env [root] (avoid ++ mains.erase root) ([op] ++ need ++ consumer)
    let some (.thmInfo client) := env.checked.get.find? root | throwError "missing {root}"
    unless client.value.equal (mkApp (mkConst ``caller) (mkConst op)) do
      throwError "unexpected client instantiation {root}"
    let replaceSites := proof.value.replace fun e =>
      if e.isConstOf ``tableGuard then some (mkConst ``directGuard)
      else if e.isConstOf ``tableEnter then some (mkConst ``directEnter)
      else none
    unless original.value == replaceSites do throwError "another operation difference in {op}"
    logInfo m!"{op} matches the direct constructor proof modulo the two site implementations"
  checkPass env [``tableEnter] (interpretedSites ++ [``applyGuard]) [``bodySite,``applyRow,``eraseBuilt]
  checkPass env [``tableGuard] interpretedSites [``headSite,``applyGuard,``eraseBuilt]
  checkPass env [``emptyDirect] (blocked ++ routes ++ specializedSites ++ [``writes,``directEnter])
    (live ++ [``emptyWith,``directGuard,``interpreted,``Range.sub])
  checkPass env [``emptyTable] (blocked ++ routes ++ interpretedSites ++ [``writes,``tableEnter])
    (live ++ [``emptyWith,``tableGuard,``applyGuard,``eraseBuilt,``Range.sub])
  checkPass env [``caller] (blocked ++ routes ++ interpretedSites ++ specializedSites) consumer
  checkParts env [`ResidualErase,`ResidualEraseRun,`ResidualEraseCaller,`ResidualEraseChecks]
    blocked (routes ++ mains ++ [``emptyDirect,``emptyTable,``changed,``rejected,``wrongExit,
      ``missingDecrement,``unpaid,``stillLive])
end ResidualCases.Erase
