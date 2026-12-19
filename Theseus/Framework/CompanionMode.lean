import Theseus.Framework.Companion

/-! Only registered primary contracts for this program and companion
contracts at the same abstract index are eligible. The last parameter
of a candidate companion supplies its extra dictionary argument. -/
namespace Theseus.Framework.Companion
open Logic Lean Meta Elab Tactic

private def partners (first : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let mut out := #[]
  for other in ← getLCtx do
    if other.isImplementationDetail || !other.type.isApp || !(← isProp other.type) then continue
    let key := other.type.appArg!
    let some expected ← observing? (mkAppM ``requires #[first,key]) | continue
    if ← withoutModifyingMCtx (isDefEq expected other.type) then
      out := out.push (key,other.toExpr)
  return out

@[tactic cppClient] def execute : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let mut choices := #[]
  let mut site := none
  let mut failure := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    let args := decl.type.getAppArgs
    if args.size < 2 then continue
    unless ← withoutModifyingMCtx (isDefEq args[args.size - 2]! p) do continue
    let family := mkAppN decl.type.getAppFn (args.extract 0 (args.size - 2))
    let some query ← observing? (mkAppM ``read #[family,p]) | continue
    let paired ← partners decl.toExpr
    let packed ← whnf query
    if packed.isAppOf ``Except.error && !paired.isEmpty then
      let reason ← ConfigEval.EvalExpr.evalListExpr ConfigEval.EvalExpr.evalStringExpr packed.appArg!
      failure := some (String.intercalate " " reason)
      continue
    let_expr Except.ok _ _ a := packed | continue
    let pos ← whnf (← mkAppM ``position #[decl.toExpr,a])
    site := some ((getStringValue? pos).getD "entry")
    for (key,second) in paired do
      choices := choices.push (decl.toExpr,key,second,query)
  let some location := site | do
    if let some msg := failure then throwError "could not read paired caller, {msg}"
    throwUnsupportedSyntax
  let #[(contract,key,second,query)] := choices | do
    let cause := if choices.isEmpty then "missing compatible companion" else "ambiguous contracts"
    (← getMainGoal).setTag (Name.mkSimple (location ++ " " ++ cause))
    return
  let left ← Term.exprToSyntax contract
  let extra ← Term.exprToSyntax key
  let right ← Term.exprToSyntax second
  let parameters ← Term.exprToSyntax query
  let siblings := (← getGoals).drop 1
  evalTactic (← `(tactic| focus (
    refine verify $left $extra $right (cpp_select% ($parameters)) ?entry ?precondition ?answer
    all_goals try rfl)))
  for g in ← getGoals do
    unless siblings.contains g do
      g.setTag ((← g.getTag).eraseMacroScopes ++ Name.mkSimple location)

end Theseus.Framework.Companion
