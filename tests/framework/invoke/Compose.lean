import tests.framework.invoke.PairScope
import tests.framework.invoke.Cursor
import Theseus.Framework.Client

/-! Public client mode for the two contract interfaces. Decode one
guard at a time, checking every decoded term again by unification.
Never inspect a provider proof or a successful earlier consumer. -/
noncomputable section
namespace InvokeCases.Sequence
open Theseus Theseus.Framework Theseus.Logic
open InvokeCases.Region

private def condition : Stmt → Option Accumulator.Client.Check
  | .branch (.unary i "!" false (.call c _ [_])) fail .skip =>
    some ⟨true,i.atLoc,c.atLoc,fail⟩
  | .branch (.call c _ [_]) fail .skip => some ⟨false,c.atLoc,c.atLoc,fail⟩
  | _ => none

private def paired : Stmt → Option Owner.Client.Test
  | .block [_,_,.branch (.unary i "!" false (.call c _ [_,.var a _])) fail .skip] =>
    some ⟨true,i.atLoc,c.atLoc,a.atLoc,fail⟩
  | _ => none

open Lean Meta Elab Tactic

elab "cpp_slot_reduce" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let t ← Meta.transform t (pre := fun e => do
    if e.isAppOfArity ``Theseus.Library.Unique.Site.root 1 ||
       e.isAppOfArity ``Theseus.Library.Unique.Site.member 1 ||
       e.isAppOfArity ``Prod.fst 3 then
      let some q ← unfoldDefinition? e | return .continue
      let some r ← reduceProj? q | return .continue
      return .done r
    return .continue)
  replaceMainGoal [← (← getMainGoal).change t]

macro "cpp_slots" : tactic =>
  `(tactic| (cpp_slot_reduce; (try simp only [sample,Array.size_replicate]); all_goals omega))

private def localProof (kind : Name) : TacticM Term := do
  let mut found := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && decl.type.isAppOf kind then
      found := found.push decl.toExpr
  let #[e] := found | throwError "expected a unique {kind} contract, found {found.size}"
  Term.exprToSyntax e

private def read? (f : Name) (st : Lean.Expr) : TacticM (Option Term) := do
  let_expr Option.some _ e := ← whnf (← mkAppM f #[st]) | return none
  return some (← Term.exprToSyntax e)

private def scope (test : Term) : TacticM Unit := do
  let other ← localProof ``Owner.Client.Ops
  let active ← localProof ``Owner.Client.Active
  let drop ← localProof ``Owner.Destroy
  let mut candidates := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let .forallE _ ty _ _ := ← whnf decl.type | continue
    unless ty.isConstOf ``Iris.GName do continue
    if candidates.size ≥ 32 then throwError "constructor search budget exceeded"
    candidates := candidates.push decl.toExpr
  let mut matchesInit := #[]
  for e in candidates do
    let ctor ← Term.exprToSyntax e
    let step ← `(tactic| apply Region.run $other $active $drop $ctor $test)
    let saved ← saveState
    let accepted ← observing? (withoutRecover (evalTactic step))
    saved.restore
    if accepted.isSome then
      matchesInit := matchesInit.push step
  let #[step] := matchesInit | throwError "expected one constructor pair, found {matchesInit.size}"
  evalTactic step
  evalTactic (← `(tactic| (
    case checks => rfl
    case matchesCall => intro; rfl
    case owned => intro; rfl
    case fresh => intro; constructor <;> cpp_slots
    case expose => intro m out h; cases h; constructor <;> assumption
    case ready => intro m size; constructor <;> cpp_slots)))

private def consume : TacticM Unit := withMainContext do
  let life ← localProof ``Accumulator.Client.Lifetime
  let ops ← localProof ``Accumulator.Spec
  evalTactic (← `(tactic| refine start $life (by rfl) (by assumption) (by assumption)
    (by unfold Accumulator.Bound; decide) ?_))
  for _ in [:64] do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOf ``Cursor do throwError "expected a continuation"
    let_expr List.cons _ st _ := ← whnf t.appArg! | throwError "missing final observation"
    if let some test ← read? ``condition st then
      evalTactic (← `(tactic| (
        apply update $test $ops
        case agree => rfl
        case room => decide)))
    else if let some test ← read? ``paired st then
      evalTactic (← `(tactic| apply interleave))
      scope test
      evalTactic (← `(tactic| (
        case stable => assumption
        case room => decide)))
    else if (← whnf st).isAppOf ``Stmt.ret then
      evalTactic (← `(tactic| (apply observe $ops; all_goals first | rfl | decide)))
      return
    else throwError "unsupported client statement {st}"
  throwError "client exceeded the statement budget"

@[tactic Theseus.Framework.cppClient] def sequenceClient : Tactic := fun _ => withMainContext do
  unless (← instantiateMVars (← getMainTarget)).isAppOf ``Owner.Client.Complete do
    throwUnsupportedSyntax
  focus consume

end InvokeCases.Sequence
