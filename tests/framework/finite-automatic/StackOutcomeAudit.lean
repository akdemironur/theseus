import StackOutcome
import StackOutcomeControls
import tests.framework.AuditModules

namespace BitStack
open Lean Theseus Tests Framework.Finite Logic

example (o : Outcome) : OutcomeOf program o ↔ o = .normal answer := classified o

#print axioms onlyWitnessed
#print axioms classified
#print axioms Controls.repaired

/-- Inspect the actual application. Equality of propositions alone allows
    any other proof with the same type. -/
private def inspectRoot (env : Environment) (name : Name) : CoreM Unit := do
  let some (.thmInfo result) := env.checked.get.find? name | throwError "missing result {name}"
  let body := result.value.consumeMData
  unless body.isAppOfArity ``onlyWitnessed 4 &&
      body.getAppArgs.toList.take 2 == [mkConst ``program, mkConst ``answer] &&
      body.appArg! == mkConst ``witness do
    throwError "expected the generic outcome rule and the independent witness at {name}"
  let safety := body.appFn!.appArg!.consumeMData
  unless safety.isAppOf ``Certified.main && safety.appArg! == mkConst ``linked do
    throwError "expected linked client safety at {name}"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for mod in [`StackControls, `StackAudit] do
    if env.header.moduleNames.contains mod then throwError "forbidden prior module {mod}"
  if env.contains `BitStack.exactResult then throwError "prior result in the environment"
  let forbidden := [`BitStack.exactResult, ``Certified.exactResult, `Theseus.Applications]
  let both := [``onlyWitnessed, ``VerifiedMain.only, ``Certified.main, ``linked, ``witness,
    ``program, ``answer, ``Certified.link, ``caller, ``operations, ``Provider.owned, ``Library.Execution.witness]
  for (root, sibling) in [(``classified, ``Controls.repaired), (``Controls.repaired, ``classified)] do
    inspectRoot env root
    checkPass env [root] (sibling :: forbidden) both
  checkModules env [`StackOutcome, `StackOutcomeControls] forbidden both
  checkModules env [`Theseus.Framework.FiniteOutcome] (`BitStack :: forbidden) [``onlyWitnessed]
  checkPass env [``onlyWitnessed] (`BitStack :: forbidden) [``VerifiedMain.only]
  checkPass env [``linked] (``witness :: `Theseus.Library.Execution :: forbidden)
    [``operations, ``caller, ``Provider.expose, ``Provider.prefix, ``Sound.invariant]
  checkPass env [``witness] ([``linked, ``operations, ``caller, ``api] ++ forbidden)
    [``program, ``answer, ``Library.Execution.witness]

end BitStack
