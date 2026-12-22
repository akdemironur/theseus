import tests.framework.lowering.EntryReflectDirect
import tests.framework.lowering.EntryReflectChecked
import tests.framework.lowering.AllOrders
import tests.framework.lowering.ReflectNegative
import tests.framework.lowering.EntryAudit

namespace Theseus.Tests.Lowering
open Lean Framework Framework.Lower

set_option maxHeartbeats 24000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let excluded := [`Theseus.Frontend,`Theseus.Machine,``Theseus.run]
  let samples := [`Theseus.Tests.Lowering.EntryCases,`Theseus.Tests.Lowering.ExitSites,
    ``typedFault,``sumResult,``findResult,``sumTrace,``findTrace,``normal_path,``snapshot]
  let checked := [`Theseus.Tests.Lowering.EntryChecked,``Certificate,``sumOK,``findOK]
  let direct := [`Theseus.Tests.Lowering.EntryDirect,`Theseus.Tests.Lowering.Direct]
  let target := [``Step,``Steps,``Config.image,``Cmd.code,``Fn.emit,``program,``Entry.call,
    ``CoreLife.outgoing,``Entry.Dispatch,``Prefix.simulate,``Entry.simulate]
  let select := [``Certificate.selected,``Algorithm.Checked,``selectionRead,``loweringRead,
    ``Binding.Holds,``program_declarations]
  let backward := [``Entry.reflect,``Prefix.reflect,``Move.reflect,``fixedSuccessors.unique,
    ``CoreLife.mem_outgoing,``ScalarOrders,``plain,``Memory.unspecifiedEq]
  let forward := [``Entry.simulate,``Entry.dispatch,``Entry.binding,``Prefix.simulate,
    ``Move.matches,``Entry.prepare,``Step.invoke,``Fn.entry,``Memory.bind]
  let transfer := forward ++ backward
  let prior := excluded ++ samples ++ [`Theseus.Framework.Lower.ReflectNegative]
  let proof := [``Profile.checked,``Profile.join,``Profile.fork,``Profile.finish,
    ``Profile.back,``Profile.same,``Profile.terminal,``Profile.line,``plain,``next]
  -- Source certificates have no dependency on the native machine,
  -- the lowering, a checker verdict or any of the earlier trace proofs.
  checkModules env [`tests.framework.lowering.Profile,`tests.framework.lowering.Profiles]
    (target ++ prior ++ direct ++ checked) proof
  checkPass env [``ReflectNegative.noConverse] (excluded ++ samples ++ direct ++ checked ++
    [``Move.reflect,``Prefix.reflect]) [``Step.onePastEq,``ReflectNegative.missing,
      ``ReflectNegative.unspecified,``ReflectNegative.forced]
  for (root,other,required,profile) in [
      (``AllOrders.sumTwo,``findOK,``sumOK,``Profiles.sumTwo),
      (``AllOrders.findTwo,``sumOK,``findOK,``Profiles.findTwo),
      (``AllOrders.sumFallback,``findOK,``sumOK,``Profiles.sumFallback),
      (``AllOrders.findSkipped,``sumOK,``findOK,``Profiles.findSkipped),
      (``AllOrders.uninitialized,``sumOK,``findOK,``Profiles.uninitialized)] do
    checkPass env [root] (other :: prior ++ direct)
      ([required,profile,``Entry.complete,``Entry.final_iff,``Entry.steps_iff,``Entry.silent_endpoint,
        ``Profile.bound,``Profile.finals,``Acc.intro] ++ transfer ++ proof ++ select)
  let older := [`Theseus.Tests.Lowering.AllOrders,`Theseus.Tests.Lowering.Profiles]
  checkPass env [``EqualExit.sumLastProfile] (target ++ prior ++ direct ++ checked ++ older) proof
  checkPass env [``EqualExit.sumLast] (``findOK :: prior ++ direct ++ older)
    ([``sumOK,``EqualExit.sumLastProfile,``Entry.complete,``Entry.final_iff,``Entry.steps_iff,
      ``Entry.silent_endpoint,``Profile.bound,``Profile.finals,``Acc.intro] ++ transfer ++ proof ++ select)
  checkPass env [``EqualExit.distinctCosts] (``findOK :: prior ++ direct)
    [``EqualExit.sumLast,``AllOrders.sumFallback,``Profiles.sumFallback]
  for (d,c,left,right,bridge) in [
      (``EntryDirect.sumStepsIff,``EntryChecked.sumStepsIff,``Direct.sumBody,``sumOK,``Entry.steps_iff),
      (``EntryDirect.findStepsIff,``EntryChecked.findStepsIff,``Direct.findBody,``findOK,``Entry.steps_iff),
      (``EntryDirect.sumFinalIff,``EntryChecked.sumFinalIff,``Direct.sumBody,``sumOK,``Entry.final_iff),
      (``EntryDirect.findFinalIff,``EntryChecked.findFinalIff,``Direct.findBody,``findOK,``Entry.final_iff),
      (``EntryDirect.sumOutcomesIff,``EntryChecked.sumOutcomesIff,``Direct.sumBody,``sumOK,``Entry.outcomes_iff),
      (``EntryDirect.findOutcomesIff,``EntryChecked.findOutcomesIff,``Direct.findBody,``findOK,``Entry.outcomes_iff)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo d).type (← getConstInfo c).type do
      throwError "changed endpoint {d} {c}"
    checkPass env [d] (checked ++ prior) (bridge :: left :: transfer)
    checkPass env [c] (direct ++ prior) (bridge :: right :: select ++ transfer)
    logInfo m!"matched {d} with {c}"
  checkModules env [`tests.framework.lowering.Reflect,`tests.framework.lowering.EntryReflect,
      `tests.framework.lowering.EntryReflectChecked,`tests.framework.lowering.EntryReflectDirect,
      `tests.framework.lowering.EntryComplete,`tests.framework.lowering.AllOrders,
      `tests.framework.lowering.ReflectNegative] (samples ++ excluded)
    ([``AllOrders.faultCosts,``ReflectNegative.targetFalse,``ReflectNegative.noConverse] ++
      proof ++ transfer ++ select)
  logInfo "checked nine modules, six all-order invocations and a counterexample to unrestricted reflection"

end Theseus.Tests.Lowering
