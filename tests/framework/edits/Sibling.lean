import Theseus.Framework.ProofRecall
import Lean.Elab.Tactic

/-! A local test on the two edit proofs. The existential argument occurs
in the old plan type and in a separate current resource goal. The active
resource proof, never the proposed cached term, must select it. -/
namespace Sibling
open Lean Meta Elab Tactic Theseus.Framework

private def rejected (candidate arg ty : Expr) (why : String) : TacticM Unit := do
  let saved ← Tactic.saveState
  let result ← try
    discard <| ProofRecall.applyChecked candidate arg ty
    pure "unexpected success"
  catch ex =>
    if ex.isInterrupt then throw ex
    ex.toMessageData.toString
  saved.restore true
  unless result == why do throwError "expected {why}, got {result}"

/-- Try a genuine alternative assignment through a sibling goal, restore,
then commit a different one through the same goal. Check the candidate
in the final local context and fill just the checked-plan premise. -/
def exercise (file : String) (premise : Name) : TacticM Unit := withMainContext do
  let gs ← getUnsolvedGoals
  let targets ← gs.mapM fun g => do instantiateMVars (← g.getType)
  let rows := gs.zip targets
  let [(node,ty)] := rows.filter (·.2.isAppOfArity ``Revalidate.Plan.Checked 5)
    | throwError "expected one local plan"
  let [(gate,resource)] := rows.filter (·.2.isAppOfArity premise 1)
    | throwError "expected one resource premise"
  let [(other,fixed)] := rows.filter (fun r => r.2.isAppOf ``And && !r.2.hasMVar)
    | throwError "expected one unrelated goal"
  let arg := resource.appArg!
  unless arg.isMVar && ty.getAppArgs[3]!.getAppArgs[0]! == arg &&
      ty.getAppArgs[4]!.appArg! == arg do throwError "argument is not shared"
  let origin ← getFVarFromUserName `origin
  let live ← getFVarFromUserName `live
  let old := (← inferType origin).appArg!
  let final := (← inferType live).appArg!
  unless old.isFVar && final.isFVar && old != final do throwError "distinct binders required"
  let candidate ← ProofRecall.load file
  let untouched ← other.getDecl
  let checkOther : TacticM Unit := do
    let now ← other.getDecl
    unless !(← other.isAssignedOrDelayedAssigned) && (← getUnsolvedGoals).contains other &&
        now.userName == untouched.userName && now.lctx.getFVarIds == untouched.lctx.getFVarIds &&
        (← instantiateMVars now.type) == fixed do throwError "unrelated goal changed"
  let provide (witness value : Expr) : TacticM Unit := do
    -- Only this application may solve the existential hole made by refine'.
    let children ← withAssignableSyntheticOpaque (gate.apply witness)
    unless children.isEmpty && (← instantiateMVars arg) == value &&
        !(← node.isAssignedOrDelayedAssigned) do throwError "sibling did not fix the binder"
    checkOther
  let before ← Tactic.saveState
  provide origin old
  discard <| ProofRecall.applyChecked candidate old ty
  before.restore true
  rejected candidate old ty "expected a settled local plan judgment and a local argument"
  unless (← instantiateMVars arg) == arg && !(← gate.isAssignedOrDelayedAssigned) do
    throwError "a proposal fixed the sibling"
  checkOther
  provide live final
  let current ← instantiateMVars ty
  unless !current.hasMVar && current.getAppArgs[3]!.getAppArgs[0]! == final &&
      current.getAppArgs[4]!.appArg! == final do throwError "wrong final substitution"
  rejected candidate old current "local proof has different typed inputs"
  checkOther
  let term ← node.withContext do ProofRecall.applyChecked candidate final current
  node.assign term
  pruneSolvedGoals
  checkOther
  logInfo m!"{file} accepted trial {old}, deferred unresolved, sibling fixed {final}, rejected {old}, reopened {final}, unrelated goal preserved"
end Sibling
