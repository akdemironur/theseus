import OpenControls
import tests.framework.PackageScope

namespace BitStack
open Lean Theseus Tests Framework Framework.Finite Logic

#print axioms operations
#print axioms caller
#print axioms linked
#print axioms witness
#print axioms classified
#print axioms Certified.project
#print axioms Provider.owned
#print axioms Provider.prefix
#print axioms Sound.invariant
#print axioms changedEntry
#print axioms ambiguous
#print axioms dropped
#print axioms omitted
#print axioms wrongOrder
#print axioms staleCodes
#print axioms notClosed
#print axioms uncovered
#print axioms zeroDivisor
#print axioms overflowingQuotient

/-- Audit availability separately from the constants reached by each proof.
    Reject any unlisted local module, even if no declaration uses its exports. -/
private def scope (env : Environment) (src : Name) (expected : List Name)
    (forbidden : List Name) : CoreM Unit := do
  let mut todo := [src]
  let mut seen : NameSet := {}
  while let current :: rest := todo do
    todo := rest
    if seen.contains current then continue
    seen := seen.insert current
    if forbidden.any (·.isPrefixOf current) then throwError "unexpected {current} in {src}"
    unless current == src || expected.contains current ||
        [`Theseus,`Init,`Lean,`Std,`Lake,`Qq,`Batteries,`Iris].any (·.isPrefixOf current) do
      throwError "unlisted input {current} of {src}"
    let some i := env.header.moduleNames.idxOf? current | throwError "unknown module {current}"
    for dep in env.header.moduleData[i]!.imports do todo := dep.module :: todo
  for name in expected do
    unless seen.contains name do throwError "missing {name} in {src}"

private def applied (env : Environment) (root : Name) (head : Name) (arity : Nat) : CoreM Lean.Expr := do
  let some (.thmInfo t) := env.checked.get.find? root | throwError "missing theorem {root}"
  let term := t.value.consumeMData
  unless term.isAppOfArity head arity do throwError "unexpected proof of {root} using {term.getAppFn}"
  return term

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let openInputs := [`OpenModel,`OpenEntry,`ParametricClient]
  let link := [`StackHeader,`StackProgram,`OpenClient,`OpenProvider,`EntryLink] ++ openInputs
  let noProofs := [`Theseus.Applications,`Theseus.Library.Execution,`Theseus.Framework.FiniteWitness]
  let noProviders := [`Theseus.Framework.FiniteMode,`Theseus.Framework.FiniteSequence,
    `Theseus.Framework.FiniteLink]
  scope env `OpenEntry [] (noProofs ++ [`Theseus.Framework])
  scope env `OpenModel [] (noProofs ++ noProviders)
  scope env `OpenClient openInputs (noProofs ++ noProviders)
  scope env `OpenProvider [`StackHeader,`OpenModel] (`Theseus.Framework.FiniteClient :: noProofs)
  scope env `OpenLink link noProofs
  scope env `OpenWitness [`StackProgram] [`Theseus.Framework.FiniteMode,`Theseus.Framework.FiniteClient]
  scope env `OpenOutcome (`OpenLink :: `OpenWitness :: link) [`Theseus.Applications]
  let modules := [`OpenOutcome,`OpenLink,`OpenWitness,`OpenClientControls,`OpenControls] ++ link
  checkScope env modules
  let hidden := [``witness,``run,``initial_sound,`Theseus.Library.Execution]
  checkPass env [``operations] ([``program,``caller,``linked,``entryBody,``answer] ++ hidden)
    [``header,``api,``Direct.prove,``Definition.link,``Ready.ret,``Ready.scope,
      ``Ready.take,``Ready.pass,``quotient,``remainder,``Source.Updates.assign]
  checkPass env [``caller] ([``program,``header,``operations,``linked,``Direct.prove,``Provider.expose] ++ hidden)
    [``api,``entryBody,``Interface,``Source.Main.begin,``Source.Main.call,``Source.Resume.call,
     ``outer,``Source.Finish.ret]
  checkPass env [``linked] hidden
    [``Certified.project,``ExactEntry.mk,``ExactEntry.dispatch,``Certified.link,``Covers,``Header.Linked,
     ``operations,``caller,``Direct.public,``Provider.owned,``Provider.prefix,``Sound.invariant,
     ``Triple.frame,``VerifiedMain.normal]
  checkPass env [``witness] [``header,``operations,``caller,``linked,``api,``answer]
    [``Library.Execution.witness,``program]
  checkPass env [``classified] [``Certified.exactResult]
    [``onlyWitnessed,``linked,``witness,``VerifiedMain.only]
  let installation ← applied env ``linked ``Certified.project 12
  let args := installation.getAppArgs
  unless args[6]!.isConstOf ``entryBody && args[9]!.isAppOf ``ExactEntry.mk &&
      args[10]!.isConstOf ``operations && args[11]!.isConstOf ``caller do
    throwError "changed entry or provider at installation"
  let result ← applied env ``classified ``onlyWitnessed 4
  let safety := result.appFn!.appArg!.consumeMData
  unless safety.isAppOf ``Certified.main && safety.appArg!.isConstOf ``linked &&
      result.appArg!.isConstOf ``witness do throwError "changed safety proof or witness"
  let engine := [`Theseus.Framework.Finite,`Theseus.Framework.FiniteAPI,`Theseus.Framework.FiniteMode,
    `Theseus.Framework.FiniteSequence,`Theseus.Framework.FiniteClient,`Theseus.Framework.FiniteLink,
    `Theseus.Framework.FiniteWitness,`Theseus.Framework.FiniteOutcome,`EntryLink,`ParametricClient]
  checkParts env engine [`BitStack] [``Certified.project,``Provider.prefix,``onlyWitnessed]
  checkParts env modules [] [``classified,``changedEntry,``ambiguous,``dropped,``omitted,``wrongOrder,
    ``staleCodes,``notClosed,``uncovered,``zeroDivisor,``overflowingQuotient]

end BitStack
