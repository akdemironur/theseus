import StackProgram
import ProjectEntry
import OpenAudit

/-! Only this downstream check imports the command that emits the entry.
    Validate its positive result and first errors independently of the
    kernel equality used in the link. -/
namespace BitStack.EntryAudit
open Theseus Lean Theseus.Tests

set_option maxRecDepth 8192

theorem projected : projectBody program = .ok entryBody := rfl

theorem duplicateRejected :
    projectBody duplicate = .error "expected a unique main" := rfl

theorem noEntry : projectBody header = .error "expected a unique main" := rfl

def changedType : Program :=
  {program with funcs := header.funcs ++ [{Framework.Finite.mainFn entryBody with result := .bool}]}

theorem badSignature :
    projectBody changedType = .error "expected a standalone integer entry" := rfl

#print axioms projected
#print axioms duplicateRejected
#print axioms noEntry
#print axioms badSignature

set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let independent := [``caller,``operations,``linked,``witness,``classified]
  checkPass env independent [``projectBody,``_root_.main,`BitStack.EntryAudit] []
  checkPass env [``projected,``duplicateRejected,``noEntry,``badSignature] independent
    [``projectBody,``program,``entryBody,``duplicate,``header]
  checkParts env [`ProjectEntry] (independent ++ [``entryBody,``api,``answer,``header])
    [``program,``projectBody,``_root_.main]

end BitStack.EntryAudit
