import tests.framework.AuditModules
import ExplainChecks

namespace ExplainAudit
open Lean Theseus Tests Framework Framework.Buffer Discovery Failure ExplainChecks

set_option maxHeartbeats 6000000

private def switchEdge (index path : Nat) : Explain.Query :=
  { secondEdge.query with attempt := match secondEdge.query.attempt with
      | .step r _ _ hs f => .step r index path hs f
      | a => a }

/-- The same vector does not refute the other branch. -/
theorem other :
    (Explain.resolve Examples.Weight.selected (switchEdge 0 0)).any
      (fun t => Failure.check t secondEdge.vector) = false := by decide

/-- Supplying the other path label without changing the edge is invalid. -/
theorem mismatch :
    (Explain.resolve Examples.Weight.selected (switchEdge 1 0)).isSome = false := by decide

/-- A vector must meet the original hypotheses. Here the guard is false. -/
theorem badVector :
    (Explain.resolve Examples.Weight.selected secondEdge.query).any
      (fun t => Failure.check t [0,0,0,0]) = false := by decide

/-- error: unknown, no violation within 1 vectors -/
#guard_msgs in
cpp_explain_discovery short from Examples.Weight.selected on "step" 12 within 1

/-- error: no such exit implication among 0 -/
#guard_msgs in
cpp_explain_discovery stale from Examples.Overshoot.selected on "exit" 0 within 50

/-- error: countermodel budget exceeds 4096 -/
#guard_msgs in
cpp_explain_discovery excessive from Examples.Weight.selected on "step" 12 within 4097

#print axioms Explain.checked
#print axioms other
#print axioms mismatch
#print axioms badVector

set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for n in [`ExplainAudit.short,`ExplainAudit.stale,`ExplainAudit.excessive] do
    for decl in [n, n ++ `query, n ++ `vector] do
      if env.contains decl then throwError "unexpected result {decl}"
  let prior := [``Strength.Affine.correct,``Examples.Weight.correct,``Examples.Overshoot.correct]
  let noSearch := [``unprovedRows,``suggest,``Failure.diagnose,``Failure.search]
  for (proof,selected) in [(``ExplainChecks.initial,``Strength.Affine.selected),
      (``ExplainChecks.path,``Examples.Weight.selected),(``later,``Examples.Overshoot.selected),
      (``exits,``Examples.Overshoot.selected)] do
    checkPass env [proof] (prior ++ noSearch) [selected,``Explain.checked,``Explain.resolve,
      ``Mutable.Flow.discover,``Space.edges,``Failure.sound,``Failure.refute]
  for proof in prior do
    checkPass env [proof] (`ExplainChecks :: `Theseus.Framework.Buffer.Discovery.Explain ::
      `Theseus.Framework.Buffer.Discovery.Failure :: noSearch) [``Runs.discover,``Mutable.implement]
  logInfo "checked discovery refutations and separate provider dependencies"

end ExplainAudit
