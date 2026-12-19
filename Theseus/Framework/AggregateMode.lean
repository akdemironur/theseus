import Theseus.Framework.AggregateClient

namespace Theseus.Framework.Aggregate
open Logic Lean Meta Elab Tactic

/-- Only registered local contracts for the current program participate.
The selected dictionary still has to check against the exact callee key. -/
@[tactic cppClient] def execute : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let mut registered := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    let args := decl.type.getAppArgs
    if args.size < 2 then continue
    unless ← isDefEq args[args.size - 2]! p do continue
    let family := mkAppN decl.type.getAppFn (args.extract 0 (args.size - 2))
    let some extracted ← observing? (mkAppM ``arguments #[family,p]) | continue
    registered := registered.push (decl.toExpr,extracted)
  if registered.isEmpty then throwUnsupportedSyntax
  let parsed ← whnf (← mkAppM ``parse #[p])
  let_expr Except.ok _ _ site := parsed
    | throwError "expected local literal array and record, optional probe and converted two-argument return"
  let final ← mkAppM ``Source.last #[site]
  let key ← whnf (← mkAppM ``Use.key #[final])
  let position ← whnf (← mkAppM ``Use.site #[final])
  let loc := (getStringValue? position).getD "call"
  let mut candidates := #[]
  let mut errors := #[]
  for (proof,q) in registered do
    let packed ← whnf q
    if packed.isAppOf ``Except.error then
      let parts ← ConfigEval.EvalExpr.evalListExpr ConfigEval.EvalExpr.evalStringExpr packed.appArg!
      errors := errors.push (String.intercalate " " parts)
      continue
    let_expr Except.ok _ _ a := packed | continue
    let_expr Eq _ expected actual := ← whnf (← mkAppM ``applicable #[proof,a]) | continue
    if ← isDefEq expected actual then candidates := candidates.push (proof,q)
  if candidates.size != 1 then
    let name := (getStringValue? key).getD "call"
    let reason := if candidates.isEmpty then "no compatible dictionary" else "ambiguous dictionaries"
    let tag := String.intercalate " " ([loc,reason,"for",name] ++ errors.toList)
    (← getMainGoal).setTag (Name.mkSimple tag)
    return
  let proof ← Term.exprToSyntax candidates[0]!.1
  let query ← Term.exprToSyntax candidates[0]!.2
  let others := (← getGoals).drop 1
  evalTactic (← `(tactic| focus (
    refine close $proof (cpp_select% ($query)) rfl ?entry ?pre ?answer
    case' entry => try constructor <;> rfl
    all_goals try rfl)))
  for g in ← getGoals do
    unless others.contains g do g.setTag ((← g.getTag).eraseMacroScopes ++ Name.mkSimple loc)

end Theseus.Framework.Aggregate
