import InspectErase
import InspectEraseCaller
import ConditionsLoop
import tests.framework.KernelDeps

/-! Bring in the original declaration only after building both roles. -/
namespace Theseus.Tests.InspectErase
open Lean Framework Logic

theorem installed : VerifiedMain Erase.program (· = 17) (fun _ => False) :=
  caller clearAll

run_meta do
  let original := (← getConstInfo ``Erase.clearAll).type
  unless ← Meta.isDefEq original (← getConstInfo ``clearAll).type do
    throwError "mismatch with the original clear_all target"
  unless ← Meta.isDefEq original (mkConst ``Spec) do
    throwError "mismatch with the open caller contract"
  logInfo "Erase.clearAll, inspected clearAll and caller contract match"

set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Erase.clearAll,``Erase.remaining,``Erase.oneMore]
  checkPass env [``clearAll] old
    [``Erase.program,``selected,``sweep,``Buffer.implement,``VC.loop,``VC.advance,
      ``Invoke.Countdown.step,``Invoke.suffix]
  let blocked := ``clearAll :: ``selected :: old
  checkPass env [``caller] blocked [``Erase.program,``Buffer.Caller.ClientPlan.call]
  checkPass env [``middle] blocked [``Erase.program,``Take.rule,``Take.right]
  checkPass env [``installed] old [``caller,``clearAll]
  logInfo "checked producer, open consumer, framed application and installed proof dependencies"

#print axioms installed

end Theseus.Tests.InspectErase
