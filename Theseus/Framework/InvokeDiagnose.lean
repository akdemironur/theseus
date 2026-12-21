import Theseus.Framework.Inspect
import Theseus.Framework.Automatic.Mode

/-! Report the first unresolved operation without asserting that a proof
failure refutes a specification. No theorem is installed by a probe.
The classifier is given the residual set and source expression, never
a mutation identity, expected answer, or proof file name. -/
namespace Theseus.Framework.Invoke
open Lean Meta Elab Tactic VC.Inspect

private def declarationSite : Stmt → String
  | .seq [.decl _ (.construct i _ _)] => i.atLoc
  | _ => ""

private def identify (site : String) (nodes : List Node) : TacticM Json := do
  let (cause,obligation,detail) ← match nodes with
    | [] => pure ("none","closed",Json.null)
    | first :: _ => first.goal.withContext do
      let t ← instantiateMVars (← first.goal.getType)
      let kind ← if t.isAppOf ``Automatic.Command then do
        let (_,_,failure) ← attempt nodes first.id.path (← `(tactic| cpp_apply_operation)) true
        pure (if failure.any (·.contains "no matching operation rule") then "no-applicable-rule"
          else "unresolved-operation")
      else if t.isAppOf ``LE.le || t.isAppOf ``LT.lt then pure "missing-bound"
      else pure "unknown"
      pure (kind,"open",← describe first)
  return Json.mkObj [("schema",toJson "theseus.invoke-diagnostic/1"),
    ("site",toJson site),("cause",toJson cause),("obligation",toJson obligation),
    ("residuals",toJson nodes.length),("extraneous",toJson (nodes.length-1)),
    ("first",detail),("proof",toJson "probe"),("refutation",toJson false)]

elab "#cpp_probe_command " label:ident " : " t:term : command =>
  Command.liftTermElabM <| Term.withDeclName label.getId do
    let typ ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    forallTelescope (← instantiateMVars typ) fun _ target => do
      let target ← if target.isAppOf ``Automatic.Command then pure target else do
        let some t ← unfoldDefinition? target | throwError "expected an operation judgment"
        pure t
      unless target.isAppOf ``Automatic.Command do throwError "expected an operation judgment"
      let loc ← whnf (← mkAppM ``declarationSite #[target.getAppArgs[5]!])
      let some site := getStringValue? loc | throwError "no declaration source"
      if site.isEmpty then throwError "unsupported declaration form"
      let root ← mkFreshExprMVar target .syntheticOpaque
      let _ ← Tactic.run root.mvarId! do
        root.mvarId!.setTag (Name.mkSimple site)
        let ns ← capture
        let (_,_,stopped) ← attempt ns [] (← `(tactic| cpp_apply_operation)) true
        if stopped.isSome then
          let report ← identify site ns
          logInfo m!"{report.compress}"
          return
        let (remaining,_,fault) ← attempt ns [] (← `(tactic| (
          cpp_automatic_run
          all_goals try assumption))) false
        if let some msg := fault then throwError "incomplete operation search {msg}"
        let report ← identify site remaining
        logInfo m!"{report.compress}"

end Theseus.Framework.Invoke
