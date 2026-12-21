import SeekClientAudit
import Theseus.Applications.SeekResults

/-! The original links enter only in the comparison. Match types of
    independently checked applications, never proof objects by proof
    irrelevance. This module supplies no result to either arm. -/
namespace Theseus.Tests.SeekSchema
open Lean Meta

run_meta do
  let pairs := [
    (``contract, ``Applications.Seek.implementation),
    (``Client.verifiedPointer, ``Applications.SeekClient.verifiedPointer),
    (``Client.safePointer, ``Applications.SeekClient.safePointer),
    (``Client.exactPointer, ``Applications.SeekClient.exactPointer),
    (``Client.verifiedCursor, ``Applications.SeekClient.verifiedCursor),
    (``Client.safeCursor, ``Applications.SeekClient.safeCursor),
    (``Client.exactCursor, ``Applications.SeekClient.exactCursor),
    (``Client.verifiedGuarded, ``Applications.SeekClient.verifiedGuarded),
    (``Client.safeGuarded, ``Applications.SeekClient.safeGuarded),
    (``Client.exactGuarded, ``Applications.SeekClient.exactGuarded)]
  for (now, old) in pairs do
    let x ← getConstInfo now
    let y ← getConstInfo old
    unless x.levelParams == y.levelParams && x.type == y.type && (← isDefEq x.type y.type) do
      throwError "changed endpoint {now} versus {old}"
    logInfo m!"matching endpoint {now} and {old}"
  let crossed ← isDefEq (← getConstInfo ``Client.verifiedPointer).type
    (← getConstInfo ``Applications.SeekClient.verifiedCursor).type
  if crossed then throwError "accepted cross-program endpoint"

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env [`SeekClientAudit]
    [``Applications.Seek.implementation, ``Applications.SeekClient.verifiedPointer,
     ``Applications.SeekClient.verifiedCursor, ``Applications.SeekClient.verifiedGuarded,
     ``Applications.SeekClient.exactPointer, ``Applications.SeekClient.exactCursor,
     ``Applications.SeekClient.exactGuarded]
    [``Client.exactPointer, ``Client.exactCursor, ``Client.exactGuarded, ``contract]

end Theseus.Tests.SeekSchema
