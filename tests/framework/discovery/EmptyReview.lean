import Theseus.Framework.EmptyMode
import tests.framework.AuditModules

namespace EmptyAudit
open Lean Theseus Tests Framework.Buffer

def separate (env : Environment) (ns : Name) (roots : List Name) : CoreM Unit :=
  checkPass env roots [ns ++ `correct] []

def checkedExtension (env : Environment) (root ns : Name) : CoreM Unit := do
  let some (.thmInfo th) := env.checked.get.find? root | throwError "missing theorem {root}"
  let t := th.value.consumeMData
  unless t.isAppOfArity ``Mutable.Nullable.mk 8 do throwError "missing two arms at {root}"
  let args := t.getAppArgs
  unless args[6]!.consumeMData.isConstOf (ns ++ `correct) do
    throwError "wrong allocated proof at {root}"
  let path := args[7]!.consumeMData
  unless path.isAppOf ``Mutable.emptyOfBody do throwError "missing empty path at {root}"
  let constants := path.getUsedConstants
  for n in [ns ++ `selected, ``Scalar.Run.stopped] do
    unless constants.contains n do throwError "missing {n} at {root}"
  separate env ns constants.toList

/-- Run separately per translation unit. All three public cohorts reuse
    the same namespace for their imported C++ program. -/
def numbered (env : Environment) (mod : Name) (ids : List Nat) : CoreM Unit := do
  for id in ids do
    checkedExtension env (mod ++ Name.mkSimple s!"extended{id}")
      (`Demo.Transfer ++ Name.mkSimple s!"Positive{id}")
  checkModules env [mod] [``Scalar.implement,``Scalar.Contract.call,`EmptyExtensions]
    [``Mutable.emptyOfBody,``Scalar.Run.stopped,``Mutable.implement]
  logInfo m!"{mod} checked {ids.length} providers"

end EmptyAudit
