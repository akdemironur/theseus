import Theseus.Framework.Inspect
import Theseus.Framework.Automatic.Mode
import tests.framework.diagnostics.Site

/-! Expose the actual Right premises of the two complete client proofs.
The client steps infer each post-ledger. Discard the exploratory proof
and keep every Right premise, including each zero-cost short circuit. -/
namespace InspectGuard
open Theseus Framework Framework.Automatic Tests.Diagnostics.DiagnosticSite

variable {α : Type} {L : Ledger α} {p : Program} {xs ys : List α}
  {n d : Nat} {stop b : Bool} {v : Value} {e : Expr} {root : Definition p}
  {name : Lean.Name} {path : List Nat} {pos : Nat}

/-- Introduce a binder at a checked native expression site. -/
theorem selected (site : Bound root name path pos e)
    (step : ∀ expr, Occurrence.At p ⟨name,path⟩ root.key root.signature pos (.expr expr) →
      Right L p xs n stop expr b v ys d) : Right L p xs n stop e b v ys d :=
  step e site.certificate

theorem resolve (site : Bound root name path pos e) {expr}
    (w : Occurrence.At p ⟨name,path⟩ root.key root.signature pos (.expr expr)) : expr = e :=
  Occurrence.Node.expr.inj (w.unique site.certificate)

open Lean Meta Elab Tactic

def mark : TacticM Unit := withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``Right 11 do throwError "expected a right operand"
  let context ← VC.span ty.getAppArgs[6]!
    {route := "guard.right", kind := "condition", rule := "Theseus.Framework.Automatic.Expression.gate"}
  if context.first.isEmpty then throwError "missing native span"
  (← getMainGoal).setTag (context.tag "right")

/-- Only the resolved proposition survives the speculative pass. The
unification after restoration fixes outputs needed by later statements.
The caller must prove each postponed occurrence separately. -/
private def postpone (g : MVarId) (ty : Lean.Expr) : TacticM Unit := g.withContext do
  let saved ← Tactic.saveState
  discard <| evalTacticAt (← `(tactic| cpp_automatic_run)) g
  let proposed ← instantiateMVars ty
  saved.restore true
  if proposed.hasMVar || !(← isDefEq ty proposed) then throwError "unsettled right operand"
  if ← g.isAssigned then throwError "already solved right operand"
  setGoals [g]
  mark

elab "inspect_rights " route:term : tactic => do
  let step ← `(tactic| first | cpp_automatic_step | exact $route)
  let mut work ← getGoals
  let mut pending := #[]
  for _ in [:512] do
    let g :: rest := work | break
    work := rest
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOf ``Right then
      postpone g ty
      pending := pending.push g
    else
      work := (← evalTacticAt step g) ++ work
  unless work.isEmpty do throwError "bounded traversal exhausted"
  setGoals pending.toList

/-- Solve a real, equally labelled skipped sibling during the trial.
The inspection guard must reject this otherwise valid assignment. -/
def touchSkip : TacticM Unit := do
  let active ← getMainGoal
  for (g,d) in (← getMCtx).decls do
    if g == active || (VC.context d.userName).route != "guard.right" then continue
    if ← g.isAssignedOrDelayedAssigned then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``Right && (← isDefEq ty.getAppArgs[5]! ty.getAppArgs[7]!) then
      unless (← evalTacticAt (← `(tactic| exact Right.short)) g).isEmpty do
        throwError "failed to prove skip"
      return
  throwError "missing open skipped sibling"

/-- Remove one real registration, leaving the public contract in scope.
Probe the first unresolved operation under that reduced rule set. -/
def missingRule (rule : Name) : TacticM Unit := withoutModifyingEnv do
  let some ext := (← labelExtensionMapRef.get)[`cpp_operation]? | throwError "missing label"
  unless (← labelled `cpp_operation).contains rule do throwError "rule was never available"
  modifyEnv fun env => ext.modifyState env fun labels => labels.erase rule
  evalTactic (← `(tactic| cpp_automatic_run))
  evalTactic (← `(tactic| cpp_apply_operation))

#print axioms selected
#print axioms resolve
end InspectGuard
