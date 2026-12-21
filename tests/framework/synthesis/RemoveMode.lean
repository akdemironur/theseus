import RemoveFacts

/-! Inspect the open goals of a real partial proof before supplying
the missing component. No generated theorem is installed by the probe. -/
namespace Theseus.Tests.Remove
open Framework PropagationCases Lean Meta Elab Tactic

elab "remaining_vcs " n:num : tactic => do
  let some name ← Term.getDeclName? | throwError "expected a declaration"
  let goals ← getGoals
  unless goals.length = n.getNat do throwError "unexpected residual count"
  let mut types := #[]
  for g in goals do
    let t ← instantiateMVars (← g.getType)
    unless !(← g.isAssignedOrDelayedAssigned) && !t.hasMVar && (← isProp t) do
      throwError "expected fully determined open propositions"
    types := types.push (← ppExpr t).pretty
  logInfo (Json.mkObj [("root",toJson name.toString),("residuals",toJson types)]).compress

macro "infer_all " site:term " using " use:ident : tactic =>
  `(tactic| (
    exact $use (assemble $site (inferCap _) (inferFields _) (inferDrop _))
    remaining_vcs 0))

macro "omit_rank " site:term " using " use:ident : tactic =>
  `(tactic| (
    refine $use (assemble $site (inferCap _) (inferFields _) ?_)
    remaining_vcs 1
    guard_target =ₛ Descent (profile $site)
    fail_if_success assumption
    exact manualDrop $site))

macro "omit_invariant " site:term " using " use:ident : tactic =>
  `(tactic| (
    refine $use (assemble $site (explicitPart ?_ ?_) (inferFields _) (inferDrop _))
    remaining_vcs 2
    · guard_target =ₛ Initial (Cap (profile $site))
      fail_if_success assumption
      exact capStart $site
    · guard_target =ₛ Preserve (profile $site) (Cap (profile $site))
      fail_if_success assumption
      exact capNext $site))

macro "omit_fields " site:term " using " use:ident : tactic =>
  `(tactic| (
    refine $use (assemble $site (inferCap _) (explicitPart ?_ ?_) (inferDrop _))
    remaining_vcs 2
    · guard_target =ₛ Initial (Fields (profile $site))
      fail_if_success assumption
      exact fieldsStart $site
    · guard_target =ₛ Preserve (profile $site) (Fields (profile $site))
      fail_if_success assumption
      exact fieldsNext $site))

end Theseus.Tests.Remove
