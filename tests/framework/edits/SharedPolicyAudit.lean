import PolicyDirect
import SharedPolicy
import PolicyAnswers
import tests.framework.AuditParts

/-! Keep fresh winner observations out of the two replay proofs. -/
namespace Count.Replay.PolicyOnly
open Lean Theseus.Tests Theseus.Framework Theseus.Framework.Revalidate
open Theseus.Framework.Dependencies

/-- Even equality of every freshly recomputed answer fails to account
    for the changed first registration. -/
theorem insufficient (a : Args) :
    plan.resolve (now a (raiseAt 0)) = (prior a).answer ∧
    ¬ Plan.Matches (now a (raiseAt 0)) (prior a) :=
  ⟨(distinguish a).2.2.1,(roleControls a).2.1⟩

#print axioms insufficient

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let modules := [
    (`PolicyInput, [`ReuseCount]),
    (`PolicyDirect, [`PolicyInput]),
    (`SharedPolicy, [`PolicyInput,`Shared]),
    (`PolicyAnswers, [`PolicyInput])]
  for (name,expected) in modules do
    let some i := env.header.moduleNames.idxOf? name | throwError "missing {name}"
    let imports := (env.header.moduleData[i]!.imports.map (·.module)).toList
    unless imports.filter (· != `Init) == expected do
      throwError "unexpected policy imports {name} {imports}"
  for (l,r) in [(``specialized,``projected),(``directControls,``roleControls)] do
    let .thmInfo x ← getConstInfo l | throwError "missing theorem {l}"
    let .thmInfo y ← getConstInfo r | throwError "missing theorem {r}"
    unless x.type.equal y.type do throwError "unequal policy targets {l} {r}"
    logInfo m!"equal policy judgments {l} {r}"
  let blocked := [``Plan.resolve,``Theseus.Framework.Revalidate.Policy.choose,``distinguish,
    ``Count.Replay.newWinner,``Count.Replay.parent,``Shared.A.rejectPolicy,`Direct,
    `Theseus.run,`Theseus.initial_sound,`Lean.ofReduceBool,`Lean.ofReduceNat]
  checkPass env [``directControls] (blocked ++ [`Shared,`Theseus.Framework.Dependencies,
    ``attach,``policyRead,``projected,``roleControls])
    [``specialized,``plan,``prior,``Plan.Matches.reads,``raiseAt]
  checkPass env [``roleControls] (blocked ++ [``specialized,``directControls])
    [``projected,``attach,``policyRead,``Shared.A.reads,``Fact.matches,
      ``Reads.capture,``plan,``prior,``raiseAt]
  checkPass env [``distinguish] [``projected,``specialized,``exercise,`Shared]
    [``Plan.resolve,``Theseus.Framework.Revalidate.Policy.choose,``prior,``raiseAt]
  checkPass env [``splitPolicy] (blocked ++ [``specialized,``projected,``exercise,`Shared])
    [``inconsistent,``patched,``raiseAt,``Reads,``Fact.evidence,``Plan.Matches.reads]
  checkParts env (modules.map Prod.fst) [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]
    [``specialized,``projected,``directControls,``roleControls,``distinguish,``splitPolicy]
  logInfo "verified independent policy projections, fresh answers and both split reads"
end Count.Replay.PolicyOnly
