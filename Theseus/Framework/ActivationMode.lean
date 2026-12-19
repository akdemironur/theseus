import Theseus.Framework.Activation
import Theseus.Framework.Reference
import Theseus.CoreValidator

/-! Run a lexical block from its open Call judgment. Candidate contracts are
ordinary terms with source and memory indices. An unsuccessful step leaves
the remaining block or cleanup and every outstanding obligation in Lean. -/
namespace Theseus.Framework.Activation
open Logic
open scoped Theseus.CoreLife.Validator

/-- Check the proposed concrete length once to avoid reducing a growing
memory expression on every frame step. -/
theorem atLength {m out : Memory} {a : Addr} (n : Nat)
    (size : m.blocks.size = n) (runtime : out.constantFloor = none) (kept : Keeps m out a n) :
    Preserves m out a := Keeps.all runtime (size ▸ kept)

open Lean Meta Elab Tactic

private def count : Nat → Lean.Expr → MetaM Nat
  | 0, _ => throwError "symbolic frame length"
  | fuel+1, e => do
    let .ok n := Kernel.whnf (← getEnv) (← getLCtx) e
      | throwError "could not compute frame length"
    if let some k := n.rawNatLit? then return k
    if n.isConstOf ``Nat.zero then return 0
    if n.isAppOf ``Nat.succ then return (← count fuel n.appArg!) + 1
    throwError "symbolic frame length"

elab "cpp_frame_size" : tactic => withMainContext do
  let_expr Preserves m _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected Preserves"
  let n ← count (← MonadRecDepth.getMaxRecDepth) (← mkAppM ``Array.size #[← mkAppM ``Memory.blocks #[m]])
  let size ← Term.exprToSyntax (mkNatLit n)
  evalTactic (← `(tactic| (apply atLength $size; case size => lifetime_eq)))

macro "cpp_kept" : tactic =>
  `(tactic| (cpp_frame_size
             · lifetime_eq
             repeat
               apply Keeps.step
               focus first
                 | apply Or.inl; lifetime_eq
                 | apply Or.inr; apply Or.inl; lifetime_eq
                 | apply Or.inr; apply Or.inr; lifetime_eq
             exact Keeps.empty))

/-- Extract a scalar or address by reducing the head constructors of a
lookup. A proposal never discharges the goal by itself. The final
equation is discharged by a kernel-checked reflexivity proof. -/
private def propose : Nat → Lean.Expr → Lean.Expr → MetaM Unit
  | 0, _, _ => throwError "symbolic lookup did not expose a location or value"
  | fuel+1, actual, expected => do
    let expected ← instantiateMVars expected
    if expected.isMVar then
      unless ← isDefEqGuarded actual expected do throwError "ill-typed lookup result"
      return
    unless expected.hasExprMVar do return
    let .ok value := Kernel.whnf (← getEnv) (← getLCtx) actual
      | throwError "symbolic lookup did not reduce"
    unless expected.isApp && value.isApp && expected.getAppFn == value.getAppFn do
      throwError "required constructor {expected.getAppFn} was not returned"
    propose fuel value.appArg! expected.appArg!

elab "cpp_scope_eq" : tactic => withMainContext do
  let some (_,lhs,rhs) := (← instantiateMVars (← getMainTarget)).eq?
    | throwError "expected a lookup equation"
  propose 3 lhs rhs
  evalTactic (← `(tactic| lifetime_eq))

macro "cpp_live_int" : tactic =>
  `(tactic| (
    apply HasInt.mk
    case nz => exact of_decide_eq_true rfl
    all_goals cpp_scope_eq))

macro "cpp_scope_read" : tactic =>
  `(tactic| repeat' first
    | (first | apply Source.Reads.localInt | apply readNoOp
       case lookup => cpp_scope_eq
       case load => cpp_scope_eq)
    | cpp_read_step)

macro "cpp_supply" : tactic =>
  `(tactic| (
    repeat
      apply Supply.cons
      case live => cpp_live_int
      case fresh => exact .inl rfl
      case kept => cpp_kept
    apply Supply.empty
    case' kept => try cpp_kept))

macro "cpp_retire" : tactic =>
  `(tactic| (
    repeat
      apply Retire.cons
      case dead => lifetime_eq
      case retired => lifetime_eq
      case kept => cpp_kept
    exact Retire.empty (by cpp_kept)))

macro "cpp_scope_call " spec:term:arg : tactic =>
  `(tactic| (
    apply Body.call (CallLocal.mk _ _ _ _) $spec
    case part => cpp_spatial
    case' kept => try cpp_kept
    case' arg => try exact Eval.var rfl
    case' live => try cpp_live_int
    case' init => try rfl
    case' fresh => try first | exact .inr rfl | exact .inl rfl
    case' result => try cpp_live_int
    case' frame => try cpp_kept
    case' space => try lifetime_eq))

macro "cpp_scope_branch" : tactic =>
  `(tactic| (
    apply Body.branch
    case' test =>
      first
        | apply Source.Test.lt ⟨rfl,rfl,rfl⟩
        | apply Source.Test.gt ⟨rfl,rfl,rfl⟩
        | apply Source.Test.le ⟨rfl,rfl,rfl⟩
        | apply Source.Test.ge ⟨rfl,rfl,rfl⟩
      all_goals cpp_scope_read
    case' onTrue => intro path
    case' onFalse => intro path))

macro "cpp_scope_throw" : tactic =>
  `(tactic| (
    apply Body.raise
    case' read => cpp_scope_read
    case' safe => try first | assumption | lifetime_eq
    case' frame => try cpp_kept
    all_goals try lifetime_eq))

macro "cpp_scope_return" : tactic =>
  `(tactic| (
    apply Body.ret
    case' read => cpp_scope_read
    case' next => try lifetime_eq))

macro "cpp_scope_early" : tactic =>
  `(tactic| (
    apply Body.bracedRet
    case' read => cpp_scope_read
    case' next => try lifetime_eq))

macro "cpp_scope_cleanup" : tactic =>
  `(tactic| first
    | apply Cleaning.scalar
      case queue => lifetime_eq
      case' valid => try lifetime_eq
      case' plain => try lifetime_eq
      case' leaf => try lifetime_eq
      case' dead => try lifetime_eq
      case' frame => try cpp_kept
    | apply Cleaning.done
      case queue => lifetime_eq
      case' quiet => try lifetime_eq
      case' release => try cpp_retire)

macro "cpp_scope_destroy " spec:term:arg : tactic =>
  `(tactic| (
    apply Cleaning.explicit $spec
    case queue => lifetime_eq
    case input => lifetime_eq
    case' ready => try cpp_spatial))

elab "cpp_scope_enter " gathered:term:arg : tactic => withMainContext do
  let_expr Call _ p _ name _ _ _ _ _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected Call"
  let query ← mkAppM ``definition #[p,name]
  unless (← whnf query).isAppOf ``Except.ok do throwError "no unique definition for {name}"
  let d ← Term.exprToSyntax (← mkAppM ``checked #[query,← mkEqRefl (mkConst ``Bool.true)])
  evalTactic (← `(tactic| (apply enter $d $gathered rfl rfl rfl rfl rfl; cpp_supply)))

private def contracted (rules : Array (TSyntax `term)) (clean : Bool)
    (site : String) : TacticM Unit := do
  let old ← saveState
  let mut accepted := none
  for rule in rules do
    let step ← if clean then `(tactic| cpp_scope_destroy ($rule))
      else `(tactic| first | apply Body.statement ($rule) | cpp_scope_call ($rule))
    let ok ← try withoutRecover <| evalTactic step; pure true catch _ => pure false
    if ok then
      if accepted.isSome then throwError "{site}: multiple applicable contracts"
      accepted := some (← saveState)
    old.restore
  let some s := accepted | throwError "{site}: missing applicable contract"
  s.restore

syntax "cpp_scope_step" (" [" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| cpp_scope_step $[[$rules,*]]?) => withMainContext do
  let contracts := (rules.map fun rs => rs.getElems).getD #[]
  match_expr ← instantiateMVars (← getMainTarget) with
  | Body _ _ _ ss _ _ _ _ =>
      atStatement ss [``Body] do
        let_expr List.cons _ st _ := ← whnf ss | throwError "empty source block"
        let st ← whnf st
        let site := (getStringValue? (← whnf (← mkAppM ``statementSite #[st]))).getD ""
        match_expr st with
        | Stmt.skip => evalTactic (← `(tactic| apply Body.skip))
        | Stmt.branch _ _ _ => evalTactic (← `(tactic| cpp_scope_branch))
        | Stmt.ret _ => evalTactic (← `(tactic| cpp_scope_return))
        | Stmt.block nested =>
          let_expr List.cons _ front _ := ← whnf nested | throwError "empty block"
          match_expr ← whnf front with
          | Stmt.ret _ => evalTactic (← `(tactic| cpp_scope_early))
          | Stmt.eval _ => evalTactic (← `(tactic| cpp_scope_throw))
          | _ => contracted contracts false site
        | _ => contracted contracts false site
  | Cleaning _ _ _ _ _ _ _ _ _ =>
      evalTactic (← `(tactic| cpp_scope_cleanup))
        <|> contracted contracts true "pending destruction"
  | _ => throwError "expected source block or cleanup"

/-- Expose a named postcondition and its exact observation prefix. -/
elab "cpp_scope_expose" : tactic => liftMetaTactic1 fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr Iris.BI.BIBase.Entails _ _ _ post := ty | throwError "expected an entailment"
  let post := post.headBeta
  if post.isAppOf ``Iris.BI.BIBase.sep then return some g
  let some rhs ← unfoldDefinition? post | throwError "cannot expose this postcondition"
  return some (← g.change (mkApp ty.appFn! rhs.headBeta))

elab "cpp_scope_post" : tactic => withMainContext do
  let tag ← (← getMainGoal).getTag
  let siblings := (← getGoals).drop 1
  evalTactic (← `(tactic| focus
    try unfold prepended
    try cpp_scope_expose
    cpp_gather
    repeat' first | apply And.intro | lifetime_eq | (split <;> try contradiction)
    all_goals try dsimp only [Pending.result]))
  for g in ← getGoals do
    unless siblings.contains g do g.setTag (tag ++ (← g.getTag))

syntax "cpp_scope_resume" (" [" term,* "]")? : tactic
syntax "cpp_scope " term:arg (" [" term,* "]")? : tactic

macro_rules
| `(tactic| cpp_scope_resume $[[$rules,*]]?) =>
    `(tactic| focus
        repeat' cpp_scope_step $[[$rules,*]]?
        all_goals try cpp_scope_post)
| `(tactic| cpp_scope $args $[[$rules,*]]?) =>
    `(tactic| (cpp_scope_enter $args; cpp_scope_resume $[[$rules,*]]?))

end Theseus.Framework.Activation
