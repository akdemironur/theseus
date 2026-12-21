import MeasuredRecall

/-! Read an untrusted proof lambda rather than re-elaborating its tactic
script. The consumer constructs the current arguments and must independently
prove the new lookup and layout facts. Both the application and the enclosing
declaration undergo ordinary kernel checking. -/
namespace Choices.Measured
open Lean Meta Elab Term Theseus.Framework

private def checked (value target : Lean.Expr) (args : Array Lean.Expr) : TermElabM Lean.Expr := do
  unless value.isLambda && !(value.hasFVar || value.hasMVar || value.hasLooseBVars ||
      value.hasLevelParam || value.hasSorry) do
    throwError "expected a closed declaration proof"
  unless (← isProp target) && !target.hasMVar && !args.isEmpty &&
      args.all (fun e => !e.hasMVar && !e.hasSorry) do
    throwError "unsettled declaration inputs"
  let env ← getEnv
  for name in value.getUsedConstants do
    let some info := env.checked.get.find? name | throwError "missing proof dependency {name}"
    if info.isUnsafe || info.isPartial then throwError "unsupported proof dependency {name}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains name do
        throwError "unapproved proof assumption {name}"
  let result := mkAppN value args
  let actual ← match Kernel.check env (← instantiateLCtxMVars (← getLCtx)) result with
    | .ok ty => pure ty
    | .error e => throwError "proof arguments do not validate {e.toMessageData (← getOptions)}"
  unless ← isDefEq actual target do throwError "wrong declaration target"
  return result

elab "reopen_decl% " file:str " [" args:term,* "]" : term <= target => do
  let proposed ← CommandCost.replay (ProofRecall.load file.getString)
  let inputs ← args.getElems.mapM fun t => do
    instantiateMVars (← elabTermAndSynthesize t none)
  CommandCost.validation <| checked proposed (← instantiateMVars target) inputs
end Choices.Measured
