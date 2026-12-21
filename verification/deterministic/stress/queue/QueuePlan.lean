import Theseus.Applications.QueuePublic

/-! Replay only an ordered list of borrowed-queue rule names. There are no
    saved expressions, local constants, tactics or imported client proofs. -/
namespace QueuePlan
open Lean Meta Elab Tactic Theseus.Framework.Borrowed

-- Use the same state reductions as BorrowedMode.compact and compactState,
-- which are private. Keep arrays symbolic and let change check conversion.
private def compact : Expr → MetaM Expr
  | ds@(.app (.app ctor a) tail) => do
    if !ds.isAppOf ``List.cons then return ds
    let value ← if a.isAppOf ``Asset.object then reduce a else pure a
    return mkApp2 ctor value (← compact tail)
  | ds => pure ds

private def next (goal : Expr) (instruction : Name) : TacticM Unit := do
  let mut args := goal.getAppArgs
  if args.size != 8 || args[4]!.hasExprMVar || args[5]!.hasExprMVar then
    throwError "expected a concrete borrowed-object cursor and assets"
  args := args.set! 3 (← reduce args[3]!)
  args := args.set! 4 (← reduce args[4]!)
  args := args.set! 5 (← compact args[5]!)
  let target := mkAppN goal.getAppFn args
  if target != goal then
    replaceMainGoal [← (← getMainGoal).change target]
  let tactic ← match instruction with
    | `buffer => `(tactic| apply Plan.array)
    | `localInt => `(tactic| apply Plan.scalar)
    | `construct => `(tactic| (
        apply Plan.construct
        case lookup => rfl
        case selected => cpp_borrow_pick))
    | `push => `(tactic| (
        apply Plan.guard
        apply Effect.notTrue
        apply Effect.pass
        case matchKey => rfl
        case lookup => rfl
        case selected => cpp_borrow_pick))
    | `pop => `(tactic| (
        apply Plan.guard
        apply Effect.output
        case matchKey => rfl
        case lookup => rfl
        case selected => cpp_borrow_pick
        case cell => rfl
        case target => cpp_borrow_pick))
    | `answer => `(tactic| (
        apply Plan.returnValue
        apply Effect.literal
        case correct => first | rfl | fail "queue plan has a wrong result"))
    | `read => `(tactic| (
        apply Plan.returnValue
        apply Effect.read
        case nameAt => rfl
        case sel => cpp_borrow_pick
        case correct => first | rfl | fail "queue plan has a wrong result"))
    | _ => throwError "unknown queue instruction {instruction}"
  evalTactic tactic

/-- Consume exactly one instruction for each source statement. The ordinary
    side-condition and exit rules discharge all other goals. On any error
    the proof state is restored, including goals before the replay. -/
elab "queue_plan " spec:ident " [" steps:ident,* "]" : tactic => withMainContext do
  let saved ← saveState
  try
    let other := (← getGoals).drop 1
    setGoals [← getMainGoal]
    evalTactic (← `(tactic| (
      apply verify (Theseus.Applications.Bounded.expose $spec)
      case entry => rfl)))
    let mut pending := steps.getElems.toList
    while !(← getGoals).isEmpty do
      let goal ← instantiateMVars (← getMainTarget)
      if goal.isAppOf ``Plan then
        let step :: tail := pending | throwError "truncated queue plan"
        withRef step do next goal step.getId
        pending := tail
      else
        evalTactic (← `(tactic| cpp_borrow_next))
    unless pending.isEmpty do throwError "unused queue instructions"
    setGoals other
  catch ex =>
    saved.restore
    throw ex

end QueuePlan
