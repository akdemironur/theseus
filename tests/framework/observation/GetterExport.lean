import OldGetter
import Theseus.Framework.ProofData

/-! Read the actual body of each proof used in the original application.
    Keep the theorem constant and all loaded objects on the producer side. -/
namespace Observers.Store
open Lean Meta Theseus.Framework

private def exportBody (useName bodyName : Name) : MetaM Unit := do
  let .thmInfo app ← getConstInfo useName | throwError "expected a proved application"
  let .thmInfo source ← getConstInfo bodyName | throwError "expected a proved declaration"
  unless app.value.isAppOfArity bodyName 4 && source.value.isLambda &&
      source.levelParams.isEmpty && !source.value.hasSorry do throwError "unexpected source proof"
  let bytes ← ofExcept (ProofData.encode source.value)
  let term ← ofExcept (ProofData.decode bytes)
  let .ok actual := Kernel.check (← getEnv) {} term | throwError "invalid exported proof"
  unless ← isDefEq actual source.type do throwError "unexpected abstraction type"
  let msg := Json.mkObj [("source", toJson bodyName), ("usedBy", toJson useName),
    ("payload", toJson bytes)]
  logInfo m!"{msg.compress}"

run_meta do
  exportBody ``originalA ``carryA
  exportBody ``originalB ``carryB
end Observers.Store
