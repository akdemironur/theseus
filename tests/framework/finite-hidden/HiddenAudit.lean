import HiddenSequences
import HiddenControls
import StackCalls
import tests.framework.PackageScope

namespace BitStack.Abstract
open Lean Theseus Tests Framework Framework.Finite Logic

/-- Check the exact public type on the installed program. -/
example : contract.Sequences program := Certified.publicSequences linked

#print axioms Certified.publicSequences
#print axioms operations
#print axioms caller
#print axioms linked
#print axioms witness
#print axioms classified
#print axioms Certified.project
#print axioms Hidden.pack
#print axioms Hidden.use
#print axioms Certified.hidden
#print axioms Provider.owned
#print axioms Provider.prefix
#print axioms Sound.invariant
#print axioms changedEntry
#print axioms ambiguous
#print axioms dropped
#print axioms omitted
#print axioms wrongOrder
#print axioms assumingFull
#print axioms impossibleFull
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
  let publicTable := [`StackContract,`HiddenTable]
  let openInputs := [`OpenEntry,`HiddenClient] ++ publicTable
  let lib := [`StackHeader,`StackRepresentation] ++ publicTable
  let link := [`StackHeader,`StackProgram,`StackRepresentation,`StackConsumer,`StackLibrary,
    `EntryLink,`HiddenInstall] ++ openInputs
  let noProofs := [`Theseus.Applications,`Theseus.Library.Execution,`Theseus.Framework.FiniteWitness]
  let noProviders := [`Theseus.Framework.FiniteMode,`Theseus.Framework.FiniteSequence,
    `Theseus.Framework.FiniteLink]
  scope env `OpenEntry [] (noProofs ++ [`Theseus.Framework])
  scope env `StackContract [`HiddenTable] (noProofs ++ noProviders)
  scope env `StackRepresentation publicTable (noProofs ++ noProviders)
  scope env `StackConsumer openInputs (noProofs ++ noProviders)
  scope env `StackLibrary lib (`Theseus.Framework.FiniteClient :: noProofs)
  scope env `HiddenLink link noProofs
  scope env `OpenWitness [`StackProgram] [`Theseus.Framework.FiniteMode,`Theseus.Framework.FiniteClient]
  scope env `HiddenOutcome (`HiddenLink :: `OpenWitness :: link) [`Theseus.Applications]
  let modules := [`HiddenOutcome,`HiddenLink,`OpenWitness,`StackIsolation,`HiddenControls] ++ link
  checkScope env (`HiddenSequences :: `StackCalls :: modules)
  let blocked := [``witness,``run,``initial_sound,`Theseus.Library.Execution]
  checkPass env [``Contract.Sequences] [``api,``states,``encode,``Provider,``Model,``Contract.install]
    [``Contract.run,``Contract.program,``Contract.results,``Triple,``point,``Canonical]
  checkPass env [``Certified.publicSequences] (`BitStack :: blocked)
    [``Contract.install_run,``Certified.sequences,``Contract.Sequences]
  checkPass env [``operations] ([``program,``caller,``linked,``entryBody,``answer] ++ blocked)
    [``header,``api,``states,``encode,``Direct.prove,``Definition.link,``Ready.ret,``Ready.scope,
      ``Ready.take,``Ready.pass,``quotient,``remainder,``Source.Updates.assign]
  checkPass env [``caller] ([``program,``header,``states,``encode,``api,``operations,``linked,
      ``Direct.prove,``Provider.expose] ++ blocked)
    [``contract,``entryBody,``Hidden.use,``Interface,``Sound.initial,``Sound.total,
     ``Table.create,``Table.step,``Table.release,``PublicEntry.begin,``Source.Main.begin,
     ``Source.Main.call,``Source.Resume.call,``outer,``Source.Finish.ret]
  checkPass env [``assumingFull] ([``program,``header,``states,``encode,``api,``operations,``linked,
      ``caller,``Direct.prove,``Provider.expose] ++ blocked)
    [``fullSucceeds,``entryBody,``Hidden.use,``Sound.initial,``Sound.total,``Table.step,``Source.Resume.call]
  checkPass env [``impossibleFull] [``linked,``caller,``operations,``encode,``classified]
    [``fullSucceeds,``assumingFull,``witness,``VerifiedMain.only]
  checkPass env [``linked] blocked
    [``Certified.hidden,``Hidden.pack,``Certified.project,``ExactEntry.mk,``ExactEntry.dispatch,
     ``Certified.link,``Covers,``Header.Linked,``operations,``caller,``Direct.public,
     ``Provider.owned,``Provider.prefix,``Sound.invariant,``Triple.frame,``VerifiedMain.normal]
  checkPass env [``witness] [``header,``operations,``caller,``linked,``api,``contract,``answer]
    [``Library.Execution.witness,``program]
  checkPass env [``classified] [``Certified.exactResult]
    [``onlyWitnessed,``linked,``witness,``VerifiedMain.only]
  let installation ← applied env ``linked ``Certified.hidden 14
  let args := installation.getAppArgs
  unless args[2]!.isConstOf ``contract && args[3]!.isConstOf ``states &&
      args[4]!.isConstOf ``encode && args[7]!.isConstOf ``entryBody &&
      args[11]!.isAppOf ``ExactEntry.mk && args[12]!.isConstOf ``operations &&
      args[13]!.isConstOf ``caller do
    throwError "changed hidden link"
  let result ← applied env ``classified ``onlyWitnessed 4
  let safety := result.appFn!.appArg!.consumeMData
  unless safety.isAppOf ``Certified.main && safety.appArg!.isConstOf ``linked &&
      result.appArg!.isConstOf ``witness do throwError "changed safety proof or witness"
  let engine := [`Theseus.Framework.Finite,`Theseus.Framework.FiniteAPI,`Theseus.Framework.FiniteMode,
    `Theseus.Framework.FiniteSequence,`Theseus.Framework.FiniteClient,`Theseus.Framework.FiniteLink,
    `Theseus.Framework.FiniteWitness,`Theseus.Framework.FiniteOutcome,`EntryLink,`HiddenTable,`HiddenClient,
    `HiddenInstall,`HiddenSequences,`Theseus.Framework.PublicEntry]
  checkParts env engine [`BitStack] [``Certified.project,``Provider.prefix,``onlyWitnessed,``Hidden.use,``Certified.hidden]
  checkParts env modules [] [``classified,``impossibleFull,``changedEntry,``ambiguous,``dropped,``omitted,``wrongOrder,
    ``staleCodes,``notClosed,``uncovered,``zeroDivisor,``overflowingQuotient]

end BitStack.Abstract
