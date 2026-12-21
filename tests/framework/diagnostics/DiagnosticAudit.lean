import AwardSite
import EraseSite
import ReverseSite
import QueueSite
import GrowthSite
import UniqueSite
import TreeSite
import FailedBody
import Search
import Fifo
import CombinedSite
import MovedSite
import tests.framework.KernelDeps

/-! Read the compiled parent proofs after all probe commands have finished.
The occurrence and the restored binder are indexed independently of the
diagnostic strings. A matching name in a log cannot discharge this check. -/
namespace Theseus.Tests.Diagnostics
open Lean Meta Framework

private def audit (part rule : Name) (path : List Nat) (pos missing : Nat) : MetaM Unit := do
  let scope := `Theseus.Tests.Diagnostics ++ part
  let parent := scope ++ `repaired
  let root := scope ++ `root
  let site := scope ++ `site
  let cert := scope ++ `binding
  let b := mkConst cert
  let p ← inferType (mkConst root)
  let some program := p.getAppArgs[0]? | throwError "missing selection {root}"
  let expected ← mkAppM ``DiagnosticSite.Bound
    #[mkConst root,toExpr root,toExpr path,toExpr pos,mkConst site]
  unless ← isDefEq (← inferType b) expected do throwError "occurrence mismatch at {scope}"
  let linked ← mkAppM ``DiagnosticSite.authentic #[b]
  check linked
  let key ← whnf (← mkAppM ``Definition.key #[mkConst root])
  let some key := getStringValue? key | throwError "nonliteral key at {scope}"
  let loc ← whnf (← mkAppM ``Info.atLoc #[← mkAppM ``Theseus.Expr.info #[mkConst site]])
  let some loc := getStringValue? loc | throwError "no source at {scope}"
  let .thmInfo theoremInfo ← getConstInfo parent | throwError "missing proof {parent}"
  let env ← getEnv
  checkPass env [parent] [`InvokeCases.Award.witness,`InvokeCases.Queue.witness,
    `InvokeCases.Unique.witness,`InvokeCases.Erase.witness,`InvokeCases.CombinedAB.witness] [rule]
  lambdaTelescope theoremInfo.value fun xs body => do
    let app := body.consumeMData
    unless app.isAppOf rule do throwError "unexpected proof at {parent} {app.getAppFn}"
    let some premise := xs[missing]? | throwError "no premise {missing} at {parent}"
    let some edge := app.getAppArgs.findIdx? (·.consumeMData == premise)
      | throwError "missing restored argument {missing} at {parent}"
    unless ← isProp (← inferType premise) do throwError "nonproof argument at {parent}"
    let mut context := #[]
    for x in xs, i in [:xs.size] do
      let type ← inferType x
      context := context.push <| Json.mkObj [("index",toJson i),("name",toJson (← ppExpr x).pretty),
        ("type",toJson (← ppExpr type).pretty)]
    let target ← inferType app
    let target ← if target.isAppOf (scope ++ `target) then
      pure ((← unfoldDefinition? target).getD target) else pure target
    let data := Json.mkObj [
      ("part",toJson part), ("occurrence",toJson (Occurrence.render ⟨root,path⟩)),
      ("program",toJson (← ppExpr program).pretty),("key",toJson key),("position",toJson pos),
      ("site",toJson loc),("parent",toJson parent),("rule",toJson rule),
      ("argument",toJson edge),("restored",toJson missing),("context",Json.arr context),
      ("target",toJson (← ppExpr target).pretty)]
    logInfo m!"{data.compress}"

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 32768 in
run_meta do
  audit `AwardSite ``AwardSite.applyRule [1,0] 0 4
  audit `EraseSite ``EraseSite.applyRule [0,0] 0 12
  audit `ReverseSite ``Library.IntList.redirect [0,1,1,2,0] 5 7
  audit `QueueSite ``QueueSite.applyRule [0,1,0] 1 7
  audit `GrowthSite ``Applications.Rebuild.Scan.increment [0,2,1,1,0] 10 3
  audit `UniqueSite ``UniqueSite.applyRule [0,1,0] 5 12
  audit `TreeSite ``Buffer.Read.atIndex [3,1,3,1,2,0,1] 0 9
  audit `FailedBody ``Logic.To.raiseInt [2,0,0] 4 9
  audit `Search ``Library.Search.Raw.increment [2,1,0,0] 21 6
  audit `Fifo ``Library.Concurrent.FIFO.gather2 [1,0] 7 3
  audit `CombinedSite ``Owner.Client.send [2,2,0,0] 19 12
  audit `MovedSite ``MovedSite.applyRule [1,0] 0 4

end Theseus.Tests.Diagnostics
