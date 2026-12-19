import Theseus.Framework.Renewal
import Theseus.Framework.Obligations

namespace Theseus.Framework.Renewal
open Lean Meta Elab Tactic

/-- Supply the complete automatic slot. The rule still needs a frame,
an authorized cell and an initializer evaluated in the actual gap. -/
elab "cpp_vc_renew " slot:term:arg : tactic => focus do
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let_expr Proves _ _ site _ _ _ _ _ _ P _ := target |
      throwError "expected a renewal proof at a selected placement expression"
    let root := VC.context (← (← getMainGoal).getTag)
    let entry ← VC.span (← mkAppM ``PlacementSite.expression #[site]) root
    let text := (← ppExpr P).pretty 120
    let root := if root.route.isEmpty then "renew" else root.route ++ ".renew"
    evalTactic (← `(tactic| (
      apply renew $slot
      case' binding => try first | assumption | exact Memory.IntSlot.name $slot
      case' phase => try assumption
      case' ready => try first | exact Or.inl rfl | exact Or.inr rfl
      case' prepare =>
        intro gap reserved
        try first | exact Initializes.vacuous | exact Initializes.number (evalIndex rfl)
      case' take => try (apply Exists.intro; cpp_gather)
      case' restore => try cpp_spatial)))
    let pending ← getUnsolvedGoals
    for sub in pending, i in [:pending.length] do
      let name := (← sub.getTag).eraseMacroScopes
      let tail := name.components.getLast?.getD `pending
      let kind := match tail with
        | `prepare => "initializer"
        | `binding => "binding"
        | `phase | `ready => "lifetime"
        | _ => "footprint"
      let role := if tail == `pending then s!"pending{i}" else tail.toString
      let c := {entry with
                 route := root ++ "." ++ role, kind := kind,
                 resources := text, rule := "Theseus.Framework.Renewal.renew"}
      sub.setTag (c.tag role)

end Theseus.Framework.Renewal
