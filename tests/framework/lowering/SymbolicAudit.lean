import tests.framework.lowering.SymbolicControls
import tests.framework.lowering.SymbolicResults
import tests.framework.AuditModules

/-! Check the two universal results against the actual selections and
    exclude earlier instance proofs and the other loop's certificate. -/
namespace Theseus.Tests.Lowering
open Lean Framework Framework.Lower Symbolic

set_option maxHeartbeats 22000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let excluded := [`Theseus.Frontend,`Theseus.Machine,``Theseus.run,
    `Theseus.Tests.Lowering.EntryCases,`Theseus.Tests.Lowering.ExitSites,
    `Theseus.Tests.Lowering.Profiles,`Theseus.Tests.Lowering.AllOrders,
    `Theseus.Tests.Lowering.EqualExit,`Theseus.Tests.Lowering.Direct,
    `Theseus.Tests.Lowering.EntryDirect,``sumTrace,``findTrace,
    ``sumResult,``findResult,``normal_path,``snapshot,``typedFault]
  let target := [``Step,``Steps,``Config.image,``Cmd.code,``Fn.emit,``program,``Entry.call,
    ``CoreLife.outgoing,``Entry.Dispatch,``Prefix.simulate,``Entry.simulate,
    ``Certificate,``sumOK,``findOK]
  let proof := [``Profile.branch,``Profile.sameSlot,``Profile.past,``Profile.endAt,
    ``Profile.checked,``Profile.join,``Profile.fork,``Profile.finish,``Profile.back,
    ``Profile.same,``Profile.terminal,``Profile.line,``plain,``next]
  let dispatch := [``Certificate.selected,``Algorithm.Checked,``selectionRead,``loweringRead,
    ``Binding.Holds,``program_declarations,``Entry.dispatch,``Entry.binding,``Entry.prepare,
    ``Move.matches,``Step.invoke,``Memory.bind,``Fn.entry]
  let transfer := [``Entry.complete,``Entry.silent_endpoint,``Entry.final_iff,``Entry.steps_iff,
    ``Entry.reflect,``Prefix.reflect,``Move.reflect,``fixedSuccessors.unique,``CoreLife.mem_outgoing,
    ``ScalarOrders,``Memory.unspecifiedEq,``Entry.simulate,``Prefix.simulate,``Acc.intro,
    ``Profile.bound,``Profile.finals]
  for body in [``sumBody,``searchBody] do
    checkPass env [body] (excluded ++ target) proof
  let limits := [``allSum,``sumOK,``sumBody,``accumulate,``reach,``crossed,``EntryChecked.sumDispatch]
  let keys := [``allFind,``findOK,``searchBody,``search,``found,``EntryChecked.findDispatch]
  for (root,require,other) in [(``findExact,keys,limits),(``sumExact,limits,keys)] do
    checkPass env [root] (excluded ++ other ++ [``skipped,``differentCosts,``inverted])
      (require ++ [``visited,``Entry.Complete.typed,``Entry.Complete.exactCost] ++
        proof ++ dispatch ++ transfer)
  checkPass env [``skipped] (excluded ++ limits) keys
  checkPass env [``differentCosts] (excluded ++ keys) limits
  checkModules env [`tests.framework.lowering.BranchProfile,`tests.framework.lowering.FindSymbolic,
      `tests.framework.lowering.SumSymbolic,`tests.framework.lowering.SymbolicComplete,
      `tests.framework.lowering.SymbolicControls,`tests.framework.lowering.SymbolicResults]
    excluded [``inverted,``skipped,``differentCosts,``findExact,``sumExact]

end Theseus.Tests.Lowering
