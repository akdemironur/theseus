import RemoveSites
import RemoveControls
import tests.framework.AuditModules

namespace Theseus.Tests.Remove
open Lean Templates

private def inspect (env : Environment) (name : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.checked.get.find? name | throwError "missing theorem {name}"
  pure th

private def agreeType (env : Environment) (root ref : Name) : CoreM Unit := do
  unless Kernel.isDefEqGuarded env {} (← inspect env root).type (← inspect env ref).type do
    throwError "different types at {root} and {ref}"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let sites := [
    (``Stride.rule,``Stride.template,``Stride.automatic,[``stride,``strideRank,``strideInvariant,``strideFields]),
    (``Series.invocation,``Series.template,``Series.automatic,[``series,``seriesRank,``seriesInvariant,``seriesFields]),
    (``Erase.clear,``Erase.template,``Erase.automatic,[``erase,``eraseRank,``eraseInvariant,``eraseFields]),
    (``Scan.scan,``Scan.template,``Scan.automatic,[``scan,``scanRank,``scanInvariant,``scanFields]),
    (``Reverse.operation,``Reverse.template,``Reverse.automatic,[``reverse,``reverseRank,``reverseInvariant,``reverseFields]),
    (``Checksum.invocation,``Checksum.template,``Checksum.automatic,
      [``checksum,``checksumRank,``checksumInvariant,``checksumFields])]
  let excluded := sites.flatMap fun (_,fixed,auto,_) => [fixed,auto]
  let mechanisms := [
    ([``inferCap,``inferFields,``inferDrop],[``caps,``rates,``fees,``choose]),
    ([``inferCap,``inferFields,``manualDrop],[``caps,``rates,``fees]),
    ([``explicitPart,``capStart,``capNext,``inferFields,``inferDrop],[``rates,``fees,``choose]),
    ([``inferCap,``explicitPart,``fieldsStart,``fieldsNext,``inferDrop],[``caps,``choose])]
  let all := (mechanisms.flatMap fun (a,b) => a ++ b).eraseDups
  for ((direct,search),idx) in mechanisms.zipIdx do
    let mut roots := []
    for (common,fixed,_,arms) in sites do
      let root := arms[idx]!
      agreeType env root fixed
      let proof := (← inspect env root).value.eta
      unless proof.isAppOf common && proof.appArg!.isAppOf ``assemble do
        throwError "wrong application {root}"
      for item in direct do
        unless proof.getUsedConstants.contains item do
          throwError "{root} omitted {item}"
      roots := root :: roots
    let banned := (all.filter fun n => !(direct ++ search).contains n) ++ excluded
    checkPass env roots banned (direct ++ search)
  checkModules env [`RemoveFacts,`RemoveSites]
    (excluded ++ [``direct,``inferred,``PropagationCases.checked,``agrees]) [``assemble]
  let numeric := [``Grammar.scalarRank,``Grammar.scalarAtoms]
  let chain := [``Grammar.chainRank,``Grammar.chainAtoms]
  for n in numeric do agreeType env n ``InvariantSeries.advance
  for n in chain do agreeType env n ``InvariantList.advance
  checkPass env (numeric ++ chain)
    [``InvariantSeries.advance,``InvariantList.advance,``InvariantCases.scalarReplay,``InvariantCases.listReplay,
      ``Grammar.repaired] [``Framework.Invariant.suggest,``Framework.Invariant.certified,``Framework.Invariant.Laws.advance]
  checkModules env [`RemoveControls] [``InvariantSeries.advance,``InvariantList.advance]
    [``Grammar.reports,``agrees,``wrongRank,``needsFields,``needsCap,``needsPayment]

end Theseus.Tests.Remove
