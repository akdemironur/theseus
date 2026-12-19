import Theseus.Framework.Counted
import Theseus.Framework.Client

namespace Theseus.Framework.Counted
open Lean Meta Elab Tactic Logic

private structure Use where
  term : Lean.Expr
  obligations : List MVarId

/-- Match the ABI, program and all input values. Unknown computational
arguments are not invented. Every unresolved proposition remains a goal. -/
private def specialize (decl p key x : Lean.Expr) (count : Option Lean.Expr) :
    MetaM (Option Use) := do
  let ty ← inferType decl
  unless ← isProp ty do return none
  let some spec ← if ty.isForall || ty.isAppOf ``RefSpec || ty.isAppOf ``CanonicalRefEffect ||
      ty.isAppOf ``CountEffect then pure (some ty) else unfoldDefinition? ty | return none
  let (args, _, result) ← forallMetaTelescope spec
  let (program,fn,input,n,out) ← match_expr result with
    | RefSpec q op a b z =>
      unless ← isDefEq b z do return none
      pure (q, ← mkAppM ``refName #[op],a,none,b)
    | CanonicalRefEffect q op a b => pure (q,op,a,none,b)
    | CountEffect q op a k b => pure (q,op,a,some k,b)
    | _ => return none
  unless ← isDefEq p program <&&> isDefEq key fn <&&> isDefEq x input do return none
  match count, n with
  | some expected, some given => unless ← isDefEq expected given do return none
  | none, none => pure ()
  | _, _ => return none
  if (← instantiateMVars out).hasExprMVar then return none
  let mut goals := []
  for arg in args do
    if ← arg.mvarId!.isAssigned then continue
    let premise ← instantiateMVars (← inferType arg)
    if premise.hasExprMVar || !(← isProp premise) then return none
    goals := arg.mvarId! :: goals
  return some ⟨← instantiateMVars (mkAppN decl args),goals.reverse⟩

private def matching (p key x : Lean.Expr) (n : Option Lean.Expr) :
    TacticM (Array Use) := do
  let mut choices := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if let some hit ← specialize d.toExpr p key x n then
        choices := choices.push hit
  return choices

private def tag (choice : Use) (site : String) : TacticM Unit := do
  for g in choice.obligations do g.setTag (Name.mkSimple site)

private def label (projection : Name) (d : Lean.Expr) : MetaM String := do
  return (getStringValue? (← whnf (← mkAppM projection #[d]))).getD "counted"

private def checkedTerm (query : Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``Framework.checked #[query, ← mkEqRefl (mkConst ``Bool.true)]

private def applyCallback : TacticM Unit := focus do
  evalTactic (← `(tactic| intro remaining within))
  withMainContext do
    let_expr CanonicalRefEffect p key x _ := ← instantiateMVars (← getMainTarget)
      | throwError "expected a canonical callback obligation"
    let_expr ManyProof.Source.callee desc := key | throwError "missing callback descriptor"
    let loc ← label ``ManyProof.Locations.call (← mkAppM ``ManyProof.Source.loc #[desc])
    let choices ← matching p (← whnf key) x none
    let #[choice] := choices
      | throwError "{loc}: expected one matching contract for {← whnf key}, found {choices.size}"
    tag choice loc
    let proof ← Term.exprToSyntax choice.term
    evalTactic (← `(tactic| refine advance $proof ?_))
    for g in ← getGoals do g.setTag (Name.mkSimple loc)
    setGoals ((← getGoals) ++ choice.obligations)

@[tactic cppEnter] def enterCounted : Tactic := fun _ => withMainContext do
  let_expr Annotated p key _ _ _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let query ← mkAppM ``fromBody #[p,key]
  unless (← whnf query).isAppOf ``Except.ok do
    throwError "expected an imported counted callback in {key}"
  let selected ← checkedTerm query
  let loc ← mkAppM ``ManyProof.Source.loc #[selected]
  let test ← label ``ManyProof.Locations.test loc
  let exit ← label ``ManyProof.Locations.ret loc
  let d ← Term.exprToSyntax selected
  focus do
    evalTactic (← `(tactic| refine prove $d rfl rfl ?_ ?_ ?_ ?_ ?_ ?_))
    let goals ← getUnsolvedGoals
    let some step := goals.getLast? | throwError "missing callback obligation"
    for g in goals.dropLast, name in ["input","nonnegative","bound","initiation","exit"] do
      let site := if name == "exit" then exit else test
      g.setTag ((Name.mkSimple name) ++ Name.mkSimple site)
    setGoals [step]
    applyCallback
    setGoals (goals.dropLast ++ (← getGoals))

@[tactic cppClient] def clientCounted : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let query ← mkAppM ``fromMain #[p]
  unless (← whnf query).isAppOf ``Except.ok do throwUnsupportedSyntax
  let d ← checkedTerm query
  let key ← whnf (← mkAppM ``IntClients.MainSource.fn #[d])
  let n ← reduce (← mkAppM ``IntClients.MainSource.n #[d])
  let k ← reduce (← mkAppM ``IntClients.MainSource.k #[d])
  let loc ← label ``IntClients.MainLocations.call (← mkAppM ``IntClients.MainSource.loc #[d])
  let choices ← matching p key n (some k)
  let desc ← Term.exprToSyntax d
  let #[choice] := choices
    | focus do
        let fn ← Term.exprToSyntax key
        let first ← Term.exprToSyntax n
        let second ← Term.exprToSyntax k
        evalTactic (← `(tactic|
          refine Counted.pending $desc ⟨rfl,rfl⟩ $fn $first $second rfl rfl rfl ?_ ?_ ?_))
        let reason := s!"expected one matching contract for {key}, found {choices.size}"
        for g in ← getGoals do g.setTag ((Name.mkSimple reason) ++ Name.mkSimple loc)
        evalTactic (← `(tactic| all_goals try (unfold Fits; decide +kernel)))
  tag choice loc
  let proof ← Term.exprToSyntax choice.term
  focus do
    evalTactic (← `(tactic| refine Counted.call $desc ⟨rfl,rfl⟩ $proof ?_ ?_ ?_ ?_))
    for g in ← getGoals do g.setTag (Name.mkSimple loc)
    setGoals ((← getGoals) ++ choice.obligations)
    evalTactic (← `(tactic| all_goals try first
      | assumption | rfl | decide +kernel
      | (unfold Fits; decide +kernel) | cpp_range))

end Theseus.Framework.Counted
