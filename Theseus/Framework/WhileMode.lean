import Theseus.Framework.WhileVC
import Theseus.Framework.VCMode

namespace Theseus.Framework.VC
open Lean Meta Elab Tactic

private def labels := ["phase","initiation","footprint","initialValue","initialCost","room",
  "guard","body","preservation","frame","progress","result","cost","exit","cleanup","finalCost"]

private def condition (role : String) : String :=
  match role with
  | "initialCost" | "room" | "finalCost" => "cost"
  | "phase" | "frame" => "footprint"
  | "result" | "initialValue" => "preservation"
  | _ => role

private def display (e : Lean.Expr) : MetaM String := do
  let text := (← ppExpr e).pretty 160
  return if text.length > 120 then (text.take 120).toString ++ "…" else text

private def splitWhile (pos annotation start : Term) : TacticM Unit := focus do
  withMainContext do
    let_expr Traversal _ _ _ m _ _ _ allowance _ cleanup := ← instantiateMVars (← getMainTarget)
      | throwError "expected a Traversal with a checked while position"
    let selected ← Term.elabTermAndSynthesize pos none
    let selected ← if (← inferType selected).isAppOf ``Position then
        mkAppM ``LoopSite.ofPosition #[selected]
      else pure selected
    let pos ← Term.exprToSyntax selected
    let site ← mkAppM ``LoopSite.statement #[selected]
    let_expr Stmt.loop test body _ _ := ← withTransparency .all (whnf site)
      | throwErrorAt pos "expected a position containing a while loop"
    let ann ← Term.elabTermAndSynthesize annotation none
    let frame ← display ann
    let exitNote ← display cleanup
    let resources := s!"({frame}).footprint, {← display m}, remaining slots {← display allowance}"
    let g ← getMainGoal
    let c := context (← g.getTag)
    g.setTag ({c with kind := "body",resources}.tag "while")
    instrument "while" labels (do
      evalTactic (← `(tactic| (apply Plan.run $pos $annotation $start; case anchor => rfl)))) (some site)
    for g in ← getUnsolvedGoals, role in labels do
      let c := context (← g.getTag)
      let whereAt := match role with
        | "guard" | "exit" | "cleanup" | "finalCost" => test
        | "body" | "preservation" | "frame" | "progress" | "result" | "cost" => body
        | _ => site
      let c ← withTransparency .all (span whereAt c)
      let note := if role == "cleanup" then resources ++ ", cleanup " ++ exitNote
        else resources
      g.setTag ({c with kind := condition role,resources := note}.tag role)

elab "cpp_vc_while " pos:term:arg " using " ann:term:arg start:term:arg : tactic =>
  splitWhile pos ann start

elab_rules : tactic
| `(tactic| cpp_vc_step [$pos, $ann, $start]) => withMainContext do
  unless (← instantiateMVars (← getMainTarget)).isAppOf ``Traversal do throwUnsupportedSyntax
  splitWhile pos ann start

end Theseus.Framework.VC
