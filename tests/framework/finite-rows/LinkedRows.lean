import ProjectEntry
import StackIsolation
import EntryAudit
import ClientRows
import ProviderRows
import LiveInstall
import HiddenAudit

namespace BitStack

run_meta LiveInstall.inspect ``linked ``caller ``entryBody

set_option maxHeartbeats 8000000 in
run_meta ProviderRows.inspect ``Abstract.operations ``Abstract.api false

/-- Eliminate both exact outcome judgments at the same concrete program. -/
theorem sameAnswer : answer = Abstract.answer :=
  Theseus.Outcome.normal.inj ((Abstract.classified (.normal answer)).mp
    ((classified (.normal answer)).mpr rfl))

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  Theseus.Tests.checkPass env [``sameAnswer] [] [``classified, ``Abstract.classified, ``witness]
  Theseus.Tests.checkPass env [``classified] [`BitStack.Abstract] [``linked, ``caller, ``operations]
  Theseus.Tests.checkPass env [``Abstract.classified]
    [``classified, ``linked, ``caller, ``operations, ``api, ``answer]
    [``Abstract.linked, ``Abstract.caller, ``Abstract.operations]

end BitStack
