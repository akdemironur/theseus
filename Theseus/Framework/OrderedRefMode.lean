import Theseus.Framework.OrderedRef
import Theseus.Framework.ActivationMode
import Theseus.Framework.Client

namespace Theseus.Framework.Resumption
open Logic Lean Meta Elab Tactic

/-- A local or imported application adapter proving Dispatch. Its first
argument must be an opaque contract available in the local context. -/
register_label_attr cpp_initializer

macro "cpp_order_begin" : tactic =>
  `(tactic| first
    | refine Begin.step Arguments.block ?_
    | refine Begin.step Arguments.seq ?_
    | refine Begin.step Arguments.attempt ?_
    | refine Begin.step (Arguments.declLit rfl rfl) ?_
    | refine Begin.step (Arguments.declCall rfl) ?_)

macro "cpp_order_increment" : tactic =>
  `(tactic| (
    apply Begin.increments
    case refAt => cpp_scope_eq
    case counterAt => cpp_scope_eq
    case ref => cpp_live_int
    case counter => cpp_live_int
    case apart => exact of_decide_eq_true rfl
    case ty₁ => rfl
    case ty₂ => rfl
    case first => rfl
    case second => rfl
    case' fits₁ => try unfold Fits; decide +kernel
    case' fits₂ => try unfold Fits; decide +kernel))

elab "cpp_order_dispatch" : tactic => withMainContext do
  let_expr Dispatch _ key i _ _ _ _ _ _ _ _ _ _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a contracted invocation"
  let loc ← whnf (← mkAppM ``Info.atLoc #[i])
  let base ← saveState
  let mut found := none
  for reg in ← labelled `cpp_initializer do
    let rule ← Term.exprToSyntax (← mkConstWithFreshMVarLevels reg)
    let ok ← try
      withoutRecover <| evalTactic (← `(tactic| (apply $rule; case api => assumption)))
      pure true
    catch _ => pure false
    if ok then
      if found.isSome then throwError "{loc}: ambiguous contracts for {key}"
      found := some (← saveState)
    base.restore
  let some hit := found | throwError "{loc}: missing contract for {key}"
  hit.restore

/-- Prefer ownership supplied by the caller and the returned borrow.
The memory access itself is always checked, including at fresh bindings. -/
macro "cpp_order_read" : tactic =>
  `(tactic| repeat' first
    | (first | apply Source.Reads.localInt | apply Activation.readNoOp
       case lookup => cpp_scope_eq
       case load =>
         first
         | (apply HasInt.load
            apply HasInt.transport
            case h => assumption
            all_goals rfl)
         | cpp_scope_eq)
    | cpp_read_step)

macro "cpp_order_resume_step" : tactic =>
  `(tactic| first
    | refine Complete.step (Arguments.initInt rfl) ?_
    | refine Complete.step (Arguments.catchInt rfl rfl rfl) ?_
    | refine Complete.step (Arguments.propagate rfl rfl) ?_
    | refine Complete.step Arguments.block ?_
    | refine Complete.step (Arguments.jumpScope rfl) ?_
    | refine Complete.step Arguments.bypass ?_
    | refine Complete.step (Arguments.leave rfl) ?_
    | refine Complete.step (Arguments.endCaught rfl) ?_
    | refine Complete.step (Arguments.mainReturn rfl) ?_
    | apply Complete.ret; case' read => cpp_order_read
    | (apply Complete.branch
       case' test =>
         first
           | apply Source.Test.lt ⟨rfl,rfl,rfl⟩
           | apply Source.Test.gt ⟨rfl,rfl,rfl⟩
           | apply Source.Test.le ⟨rfl,rfl,rfl⟩
           | apply Source.Test.ge ⟨rfl,rfl,rfl⟩
         all_goals cpp_order_read
       all_goals first
         | intro h; exact (h (by decide +kernel)).elim
         | intro h; exact (absurd h (by decide +kernel)).elim
         | intro h)
    | apply Complete.done)

/-- Carry each user-written return site through the silent exit sequence. -/
elab "cpp_order_resume" : tactic => withMainContext do
  let_expr Complete _ s _ _ := ← instantiateMVars (← getMainTarget)
    | throwUnsupportedSyntax
  let parent ← (← getMainGoal).getTag
  let site ← do
    let_expr State.live k _ _ := ← whnf s | pure none
    let_expr List.cons _ op _ := ← whnf k | pure none
    let_expr Instr.exec stmt := ← whnf op | pure none
    if (← whnf stmt).isAppOf ``Stmt.ret then
      getStringValue? <$> whnf (← mkAppM ``statementSite #[stmt])
    else pure none
  let others := (← getGoals).drop 1
  evalTactic (← `(tactic| cpp_order_resume_step))
  for g in ← getGoals do
    if others.contains g then continue
    let tag ← g.getTag
    if let some loc := site then
      g.setTag (tag ++ Name.mkSimple loc)
    else if !parent.isPrefixOf tag then
      g.setTag (parent ++ tag)

private def execute : TacticM Unit := withMainContext do
  let user ← getLCtx
  let siblings := (← getGoals).drop 1
  evalTactic (← `(tactic| focus
    refine beginMain rfl ?_
    repeat cpp_order_begin
    cpp_order_increment
    case' dispatch => cpp_order_dispatch
    all_goals try first | rfl | decide +kernel | (unfold Fits; decide +kernel)
    all_goals repeat intro
    repeat' cpp_order_resume
    repeat' first
      | assumption | rfl | exact Or.inl rfl | exact Or.inr rfl
      | decide +kernel | (unfold Fits; decide +kernel) | apply And.intro))
  setGoals (← (← getGoals).mapM fun g => g.withContext do
    if siblings.contains g then return g
    let aux := (← getLCtx).getFVarIds.filter (!user.contains ·)
    g.tryClearMany aux)

@[tactic cppClient] def ordered : Tactic := fun _ => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if goal.isAppOf ``Prove then
    execute
  else if goal.isAppOf ``VerifiedMain && !(← labelled `cpp_initializer).isEmpty then
    let base ← saveState
    try
      withoutRecover do
        evalTactic (← `(tactic| apply verified))
        execute
    catch _ =>
      base.restore
      throwUnsupportedSyntax
  else throwUnsupportedSyntax

end Theseus.Framework.Resumption
