import Theseus.Framework.Continuation
import Theseus.Framework.RangeClient
import Theseus.Framework.Client

namespace Theseus.Framework.Buffer.Caller
open Logic

theorem natural (x : Int) (h : 0 ≤ x) : x = ↑x.toNat := (Int.toNat_of_nonneg h).symm

macro "cpp_buffer_step" : tactic =>
  `(tactic| first
    | (apply Main.array; case cert => rfl)
    | cpp_compose [ClientPlan.bind] using (first | rfl | exact of_decide_eq_true rfl)
    | apply ClientPlan.bind
    | apply ClientPlan.guard
    | apply ClientPlan.finish
    | apply Pointer.first
    | apply Pointer.literal
    | apply Observe.literal
    | apply Observe.localVar
    | apply Observe.cell
    | apply Observe.orFalse
    | (apply Observe.binary
       case order => rfl
       case flat => rfl
       case scalarOp => rfl
       case plain => rfl
       case pair => rfl)
    | assumption
    | rfl
    | exact of_decide_eq_true rfl
    | (apply Indexed.Automatic.Site.literal_int; unfold Fits; exact of_decide_eq_true rfl)
    | (apply natural; decide)
    | decide
    | (unfold Fits; exact of_decide_eq_true rfl))

open Lean Meta Elab Tactic

private def candidates (p : Lean.Expr) (key : Option Lean.Expr := none) :
    MetaM (Array Lean.Expr) := do
  let mut found := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    let some term ← observing? (mkAppM ``contractOf #[decl.toExpr]) | continue
    let_expr Contract program fn _ _ _ := ← inferType term | continue
    if !(← isDefEq program p) then continue
    if let some fn' := key then
      if !(← isDefEq fn fn') then continue
    found := found.push term
  return found

private def firstCall : List Stmt → String × String
  | .eval (.call i key _) :: _ => (key,i.atLoc)
  | _ => ("","")

elab "cpp_buffer_call" : tactic => withMainContext do
  let prior := (← getGoals).drop 1
  let_expr ClientPlan p _ _ _ _ ss _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected an array client"
  let call ← mkAppM ``firstCall #[ss]
  let key ← whnf (← mkAppM ``Prod.fst #[call])
  let site ← whnf (← mkAppM ``Prod.snd #[call])
  let loc := (getStringValue? site).getD "range call"
  let options ← candidates p (some key)
  if options.isEmpty then throwError "{loc}: missing range contract for {key}"
  if options.size != 1 then throwError "{loc}: ambiguous range contract for {key}"
  let proof ← Term.exprToSyntax options[0]!
  evalTactic (← `(tactic| (apply ClientPlan.call; case spec => exact $proof)))
  unless loc.isEmpty do
    for sub in ← getGoals do
      unless prior.contains sub do sub.setTag ((← sub.getTag) ++ Name.mkSimple loc)

private def isCall : List Stmt → Bool
  | .eval (.call _ _ _) :: _ => true
  | _ => false

elab "cpp_buffer_next" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.isAppOf ``ClientPlan then
    let ss := t.getAppArgs[5]!
    if (← whnf (← mkAppM ``isCall #[ss])).isConstOf ``Bool.true then
      evalTactic (← `(tactic| cpp_buffer_call))
      return
  evalTactic (← `(tactic| cpp_buffer_step))

/-- A local contract applies only when its program and exact function
    key match. A missing or ambiguous contract must not silently select
    the first hypothesis accepted by unification. -/
@[tactic cppClient] def rangeClient : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  if (← candidates p).isEmpty then throwUnsupportedSyntax
  let prior := (← getGoals).drop 1
  evalTactic (← `(tactic| focus (
    apply verify
    case entry => first | assumption | rfl
    repeat' cpp_buffer_next)))
  -- repeat' preserves a failed call as a goal. Re-run only its lookup
  -- to expose the site and reason to the user.
  for goal in ← getGoals do
    if prior.contains goal then continue
    goal.withContext do
      let_expr ClientPlan _ _ _ _ _ ss _ := ← instantiateMVars (← goal.getType) | return
      if (← whnf (← mkAppM ``isCall #[ss])).isConstOf ``Bool.true then
        let call ← mkAppM ``firstCall #[ss]
        let key ← whnf (← mkAppM ``Prod.fst #[call])
        let loc ← whnf (← mkAppM ``Prod.snd #[call])
        let site := (getStringValue? loc).getD "range call"
        let fn := (getStringValue? key).getD "symbolic key"
        let selected ← candidates p (some key)
        let reason := if selected.isEmpty then "missing range contract" else
          if selected.size > 1 then "ambiguous range contract" else "unresolved call"
        goal.setTag (Name.mkSimple s!"{site}: {reason} for {fn}")

end Theseus.Framework.Buffer.Caller
