import ChecksumBridge

/-! Refuse changes to the actual update premise, path and whole result.
These checks live outside all six successful proof declarations. -/
namespace Theseus.Tests.ChecksumBridge.Controls
open Lean Framework Templates

/-- The correct premise appears in this expression but is unused. -/
theorem unused : True :=
  let _ignored : Updates := @RecurrenceCases.checksumStep
  True.intro

private def reject (path : List Name) (goal : Lean.Expr) (reason : String) : MetaM Unit := do
  let outcome ← try
      discard <| ProofEdge.build path goal
      pure none
    catch ex =>
      if ex.isInterrupt || ex.isMaxHeartbeat || ex.isMaxRecDepth then throw ex
      pure (some (← ex.toMessageData.toString))
  let some msg := outcome | throwError "accepted malformed proof edge list"
  unless msg.contains reason do throwError "different rejection {msg}"
  logInfo msg

run_meta do
  let goal := (← getConstInfo ``bridge).type
  let first := ``RecurrenceCases.checksumStep
  let localStep := ``RecurrenceChecksum.pairUnderNode
  let body := ``RecurrenceChecksum.body
  let tail := [``Checksum.traverse,``Checksum.call,``Checksum.invocation]
  let path := first :: localStep :: body :: tail
  -- Skip the frame, swap two parents, and cross over to the series update.
  reject (first :: body :: tail) goal "missing or ambiguous direct edge"
  reject (first :: body :: localStep :: tail) goal "missing or ambiguous direct edge"
  reject (``RecurrenceCases.seriesStep :: localStep :: body :: tail) goal
    "missing or ambiguous direct edge"
  reject (first :: path) goal "expected a simple path"
  reject (path.dropLast) goal "entry or conclusion changed"
  reject path (mkConst ``Checksum.Goal) "entry or conclusion changed"
  reject [first,``unused] (← mkArrow (mkConst ``Updates) (mkConst ``True)) "entry disappears"
  let .error _ := Kernel.check (← getEnv) {}
      (mkApp (mkConst ``bridge) (mkConst ``RecurrenceCases.seriesStep))
    | throwError "accepted the source update from series at the checksum entry"
  logInfo "kernel rejected the wrong input theorem"

end Theseus.Tests.ChecksumBridge.Controls
