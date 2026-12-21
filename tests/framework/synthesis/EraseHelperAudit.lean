import EraseHelperControls
import tests.framework.AuditModules

namespace Theseus.Tests.EraseHelper
open Lean Framework

set_option maxHeartbeats 7000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Erase.clearAll,``Erase.oneMore,``Erase.remaining,``Invoke.suffix,
    ``sameData,``oldStep,``bounded,``witness,``Library.Execution.witness]
  checkPass env [``generated] (old ++ [``manual,``fold,``library,``List.foldl_flip_cons_eq_append])
    [``List.rec,``List.foldl.eq_2,``List.replicate_succ',``List.append_assoc]
  checkPass env [``library] (old ++ [``manual,``generated]) [``List.foldl_flip_cons_eq_append]
  checkPass env [``manual] (old ++ [``library,``generated,``List.foldl_flip_cons_eq_append])
    [``fold,``List.rec]
  let goal := (← getConstInfo ``Erase.clearAll).type
  for (main,operation,law,other) in
      [(``libraryMain,``byLibrary,``library,[``manual,``generated]),
       (``manualMain,``byHand,``manual,[``library,``generated]),
       (``generatedMain,``bySearch,``generated,[``library,``manual])] do
    let .thmInfo proof ← getConstInfo operation | throwError "missing operation"
    unless Kernel.isDefEqGuarded env {} proof.type goal do throwError "different contract {operation}"
    unless proof.value == mkApp (mkConst ``realize) (mkConst law) do
      throwError "unexpected law application {operation}"
    checkPass env [main] (other ++ old)
      [``caller,operation,``realize,law,``model,``write,``newest,``image,``List.foldl_append,
        ``List.reverse_cons,``Buffer.implement,``target,``Erase.program]
  checkPass env [``caller] (old ++ [``realize,``write,``model,``library,``generated,``manual]) []
  checkPass env [``witness] [``caller,``realize,``generated] [``Library.Execution.witness]
  checkModules env [`EraseHelperLaw,`EraseHelperRun] old [``byLibrary,``byHand,``bySearch]
  checkModules env [`EraseHelperControls] [``Erase.clearAll,``Erase.oneMore]
    [``wrongOrientation,``spurious,``wrongInduction,``retain,``sameData,``oldStep,``bounded,``exactResult]

end Theseus.Tests.EraseHelper
