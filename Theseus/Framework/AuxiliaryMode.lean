import Theseus.Framework.Auxiliary
import Lean.Util.CollectAxioms

/-! The lookup arm tries the fixed public algebra. Search elaborates
all bounded candidates and records unused successes. Replay rebuilds
the selected proof on the current goal without re-running alternatives. -/
namespace Theseus.Framework.Auxiliary
open Lean Meta Elab Tactic

private structure Focus where
  lhs : Term
  rhs : Term
  context : List Term

private def focus (goal : Term) : MetaM Focus := do
  let some (_,left,right) := goal.eq? | throwError "auxiliary search needs a model equality"
  let mut l := left
  let mut r := right
  let mut parents := []
  for _ in [:defaultBounds.depth] do
    unless l.isApp && r.isApp && l.appFn! == r.appFn! do break
    unless ← isDefEq (← inferType l.appArg!) (← inferType r.appArg!) do break
    parents := l.appFn! :: parents
    l := l.appArg!
    r := r.appArg!
  return ⟨l,r,parents⟩

private def finish (goal : MVarId) (proof : Term) (parents : List Term) : TacticM Unit := do
  let mut complete := proof
  for fn in parents do
    complete ← mkAppM ``congrArg #[fn,complete]
  complete ← instantiateMVars complete
  if complete.hasMVar || complete.hasSorry then throwError "unresolved auxiliary proof"
  Meta.check complete
  for name in complete.getUsedConstants do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "auxiliary proof uses unsupported axiom {ax} through {name}"
  unless ← isDefEq (← goal.getType) (← inferType complete) do
    throwError "auxiliary specialization changed the original goal"
  goal.assign complete
  replaceMainGoal []

private def validate (elapsed : Nat) : MetaM Unit := do
  if elapsed > 2_000_000 * 1000 then
    throwError "auxiliary heartbeat limit, result unknown"

private def trial (f : Focus) (recipe : Plan) (limit : Nat) :
    MetaM (Except String Discovery) := do
  try replay f.lhs f.rhs recipe limit
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat || ex.isMaxRecDepth then throw ex
    return .error (← ex.toMessageData.toString)

private def search (bounds : Bounds) (chosen : Option Nat) : TacticM Unit := withMainContext do
  let begin ← IO.getNumHeartbeats
  unless bounds.conjectures ≤ 24 && bounds.rewrites ≤ 64 do
    throwError "auxiliary policy exceeds 24 conjectures or 64 rewrites"
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar then throwError "unresolved metavariable in auxiliary query"
  if chosen.isNone then
    let standard ← normalize target (← rulesFor publicRules) bounds.rewrites
    if let .success sol := standard then
      finish goal sol.proof []
      validate ((← IO.getNumHeartbeats)-begin)
      logInfo m!"auxiliary public reuse {sol.used}"
      return
    if let .residual reason _ := standard then
      if bounds.conjectures == 0 || reason == "rewrite cycle" || reason == "rewrite limit" then
        throwError "auxiliary public lookup {reason}, original equality remains"
  let f ← focus target
  let (plans,cut) ← enumerate f.lhs f.rhs
  let mut index := chosen
  let mut proof := none
  let mut discarded := #[]
  let mut unused := #[]
  if chosen.isNone then
    for recipe in plans.take bounds.conjectures, i in [:plans.length] do
      let snapshot ← saveState
      let attempt ← trial f recipe bounds.rewrites
      match attempt with
      | .error reason => discarded := discarded.push (i,reason)
      | .ok result =>
        if index.isNone then
          index := some i
          proof := some result
        else unused := unused.push i
      snapshot.restore
      validate ((← IO.getNumHeartbeats)-begin)
  let some winner := index | do
    let why := if bounds.conjectures < plans.length then "conjecture limit"
      else cut.getD "grammar exhausted"
    throwError "auxiliary {why}, original equality remains\n{discarded}"
  let some recipe := plans[winner]? | throwError "auxiliary replay absent candidate {winner}"
  let result ← match proof with
    | some success => pure success
    | none => do
      let .ok result ← trial f recipe bounds.rewrites
        | throwError "auxiliary replay failed, original equality remains"
      pure result
  finish goal result.proof f.context
  let elapsed := (← IO.getNumHeartbeats)-begin
  validate elapsed
  logInfo <| m!"auxiliary {if chosen.isSome then "replay" else "discovery"} {winner} " ++
    m!"congruence={f.context.length} {repr recipe}\n{result.generalized}\n" ++
    m!"constructor and rewrite trace {result.used}\ndiscarded {discarded}\nunused successes {unused}\n" ++
    m!"limits {repr bounds} cut={repr cut} raw heartbeats {elapsed}"

elab "cpp_aux_lookup" : tactic => search {conjectures := 0} none

elab "cpp_aux" : tactic => search {} none

elab "cpp_aux_replay" i:num : tactic => search {} (some i.getNat)

elab "cpp_aux_limited" n:num steps:num : tactic =>
  search {conjectures := n.getNat,rewrites := steps.getNat} none

end Theseus.Framework.Auxiliary
