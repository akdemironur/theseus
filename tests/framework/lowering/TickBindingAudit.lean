import tests.framework.lowering.TickBinding
import tests.framework.AuditModules

namespace Theseus.Tests.Lowering.TickBinding
open Lean Framework Framework.Lower

#print axioms agree
#print axioms reject
#print axioms sumAgreement
#print axioms findAgreement
#print axioms sumSwapped
#print axioms findSwapped
#print axioms nativeVerdicts
#print axioms typedVerdicts

/- Require independent verdicts on the imported examples, beyond the
   joint agreement theorem. Only the native side follows statement edges. -/
set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`Theseus.Tests.Lowering.Controls,`Theseus.Tests.Lowering.Direct,
    `Theseus.Tests.Lowering.ExitSites,`Theseus.Frontend,`Theseus.Machine]
  let separate := blocked ++ [``Fn.emit,``Tick.emit,``Fn.bound,``Certificate,``agree,``reject,
    ``sumOK,``findOK,``sumAgreement,``findAgreement,``sumSwapped,``findSwapped]
  let nativeOnly := [``native,``selectionRead,``Occurrence.Node.atPath]
  let typedOnly := [``typed,``loweringRead]
  let selected := [``sumDef,``findDef,``program_declarations]
  let common := [``keyed,``Binding.read,``Occurrence,``Lower.Read]
  let examples := [``sum,``find,``program,``swap,``sumRow,``findRow,``observed]
  checkPass env [``native] (separate ++ typedOnly ++ [``Fn.forIndex,``program])
    (common ++ nativeOnly ++ [``Occurrence.child])
  checkPass env [``typed] (separate ++ nativeOnly ++ [``program])
    (common ++ typedOnly ++ [``Fn.forIndex])
  checkPass env [``nativeVerdicts] (separate ++ typedOnly ++ [``typedVerdicts])
    (common ++ nativeOnly ++ selected ++ examples)
  checkPass env [``typedVerdicts] (separate ++ nativeOnly ++ selected ++ [``nativeVerdicts])
    (common ++ typedOnly ++ examples)
  let ledger := [``Binding.Holds.exactRead,``Certificate.condition,
    ``Algorithm.Checked.atHole,``Occurrence.At.below]
  for (accepted,changed,ok,other) in [
      (``sumAgreement,``sumSwapped,``sumOK,``findOK),
      (``findAgreement,``findSwapped,``findOK,``sumOK)] do
    checkPass env [accepted] (other :: blocked) (ok :: ``agree :: ledger)
    checkPass env [changed] (other :: blocked) (ok :: ``reject :: ``swap :: nativeOnly ++ typedOnly)
  checkModules env [`tests.framework.lowering.TickBinding] blocked
    ([``nativeVerdicts,``typedVerdicts,``agree,``reject,``sumOK,``findOK] ++ ledger)
  logInfo "checked separate native and typed verdicts, agreement and both owner rejections"

end Theseus.Tests.Lowering.TickBinding
