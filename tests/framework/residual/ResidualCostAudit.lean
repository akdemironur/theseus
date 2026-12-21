import ResidualCosts
import ResidualQueueAudit

/-! Check the precise procedure returned by each measured proof.
Both sizes use the same machine, header and linked refusal sites. -/
namespace ResidualCases.Measure
open Lean Theseus Tests Framework Framework.Residual Library.Queue

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

example : short = QueueRefusal.compactSites := rfl
example : queueSites.length = 8 ∧ short.length = 2 := ⟨rfl,rfl⟩

private def claim (qs : List Residual.Site) :=
  ∃ run, Correct ``library library qs run

private def targets : List (List Name × Name × Name) := [
  ([``direct2,``normalized2,``compiled2],``short,``QueueRefusal.compactRows),
  ([``direct8,``normalized8,``compiled8],``queueSites,``queueRows)]

#print axioms direct2
#print axioms normalized2
#print axioms compiled2
#print axioms direct8
#print axioms normalized8
#print axioms compiled8

run_meta do
  let env ← getEnv
  let roots := targets.flatMap (·.1)
  let forbidden := [`Theseus.run, `Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat,
    `CommandCost, `ResidualCases.QueueRefusal, ``Normalize.prepare, ``queueBuilt, ``queueRows,
    ``specializedQueue, ``normalizedQueue, ``interpretedQueue]
  for (group,sites,rows) in targets do
    let first ← getConstInfo group.head!
    for (n,i) in group.zipIdx do
      let some (.thmInfo t) := env.checked.get.find? n | throwError "missing {n}"
      unless t.type.equal first.type do throwError "statement differs on {n}"
      unless ← Meta.isDefEq t.type (mkApp (mkConst ``claim) (mkConst sites)) do
        throwError "different quantified contract for {n}"
      let body := t.value.consumeMData
      unless body.isAppOfArity ``Exists.intro 4 do throwError "expected explicit witness {n}"
      let run := body.appFn!.appArg!.consumeMData
      let proof := body.appArg!.consumeMData
      let others := roots.filter (· != n)
      let compiledArm := i == 2
      let rule := if compiledArm then ``ResidualCases.compiled else ``ResidualCases.direct
      let deny := if compiledArm then [``ResidualCases.direct] else [``compiled,``specialize,``resumeAt]
      unless proof.isAppOf rule do throwError "wrong rule for {n}"
      let expected := if compiledArm then mkApp (mkConst ``resumeAt) (mkConst rows)
        else mkApp2 (mkConst ``interpret) (mkConst ``library) (mkConst sites)
      unless ← Meta.isDefEq run expected do throwError "unexpected procedure for {n}"
      if compiledArm then
        unless run.isAppOfArity ``resumeAt 1 && run.appArg!.isAppOf ``List.cons do
          throwError "expected literal rows for {n}"
      checkPass env [n] (others ++ forbidden ++ deny) [rule,sites,``library,``Correct,``transition]
      logInfo m!"{n} checked procedure and dependencies"
  checkParts env [`ResidualCosts, `ResidualQueueAudit] [`Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat] (roots ++
    [``QueueRefusal.tableSlice, ``QueueRefusal.overwritten, ``QueueRefusal.clients,
      ``QueueRefusal.compactClients, ``QueueRefusal.unpaid, ``QueueRefusal.stillLive, ``QueueRefusal.rejected])
  for mod in [`Theseus.Framework.ResidualLink, `ResidualQueue, `ResidualQueueAudit, `ResidualCosts] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {mod}"
    let data := env.header.moduleData[idx]!
    logInfo m!"{mod} declarations={data.constants.size} directImports={data.imports.size}"

end ResidualCases.Measure
