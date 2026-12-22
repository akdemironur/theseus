import TurnNumeric
import TurnPhysical
import TurnAssisted
import Theseus.Library.IntList.Witness
import tests.framework.KernelDeps

/-! The execution witness is imported only at the comparison boundary.
Check one result at a time so that another arm cannot supply a missing dependency. -/
namespace Theseus.Tests.InferTurn
open Lean Logic Templates Remove Library.IntList

theorem exactMain (proof : ChainCompare.Reverse) (o : Outcome) :
    OutcomeOf program o ↔ o = .normal 42 :=
  ⟨VerifiedMain.only proof,fun h => h.symm ▸ witness⟩

theorem physicalResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  exactMain physicalMain o

theorem assistedResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  exactMain assistedMain o

private def application (env : Environment) (root op : Name) : CoreM Unit := do
  let .thmInfo h ← getConstInfo root | throwError "missing result {root}"
  let .thmInfo b ← getConstInfo op | throwError "missing body {op}"
  unless Kernel.isDefEqGuarded env {} b.type (← getConstInfo ``Reverse.template).type &&
      Kernel.isDefEqGuarded env {} h.type (← getConstInfo ``AuxiliaryReverse.client).type do
    throwError "different judgment for {root}"
  let .app f x := h.value.eta | throwError "missing installation of {op}"
  unless f.equal (mkConst ``ChainCompare.caller) && x.eta.equal (mkConst op) do
    throwError "caller did not consume {op}"

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``ChainCompare.realize,``Reverse.template,``Reverse.automatic,``Reverse.operation,
    ``AuxiliaryReverse.operation,``AuxiliaryReverse.client,``AuxiliaryReverse.update,
    ``AuxiliaryCases.generated,``Applications.Nodes.reversePath,``Applications.Nodes.reverse,
    ``witness]
  let common := [``ChainCompare.caller,``Client.verify,``linked,``realize,``Reverse.stable,
    ``Reverse.executeTurn,``Reverse.advance,``ChainCompare.update,``AuxiliaryReverse.accumulate]
  let manual := [``manualFrame,``Ready.reverse_effect,``Ready.reverse_changes,``Turn.writes]
  let byHand := [``ChainCompare.byHand,``ChainCompare.carry]
  let auto := [``inferredFrame,``effect,``changed,``InferTurn.project,``updates,``summary,``table]
  let numeric := [``inferCap,``inferFields,``inferDrop]
  let cap := [``capStart,``capNext]
  let fields := [``fieldsStart,``fieldsNext]
  let fixed := cap ++ fields ++ [``manualDrop]
  let arms := [
    (``explicitMain,``explicitBody,fixed ++ [``explicitPart]),
    (``templateMain,``templateBody,[``direct]),
    (``mathMain,``mathBody,numeric),
    (``rankMain,``rankBody,[``inferCap,``inferFields,``manualDrop]),
    (``invariantMain,``invariantBody,cap ++ [``explicitPart,``inferFields,``inferDrop]),
    (``fieldsMain,``fieldsBody,fields ++ [``explicitPart,``inferCap,``inferDrop]),
    (``physicalMain,``physicalBody,numeric),
    (``assistedMain,``assistedBody,numeric)]
  let exclusive := numeric ++ fixed ++ [``direct,``explicitPart] ++
    manual ++ auto ++ byHand ++ [``helper]
  for (main,op,used) in arms do
    application env main op
    let path := used ++ (if main == ``physicalMain then auto else manual) ++
      (if main == ``assistedMain then [``helper] else byHand)
    let other := (arms.flatMap fun (m,b,_) => [m,b]).filter fun n => n != main && n != op
    checkPass env [main] (old ++ other ++ (exclusive.filter fun n => !path.contains n))
      ([op] ++ common ++ path)
  checkPass env [``helper] (old ++ byHand ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``AuxiliaryCases.relink.eq_2,``Framework.Segments.Shape.rows_append,
      ``List.reverse_cons,``List.append_assoc]
  checkPass env [``staleGeneration] [``effect,``manualFrame] [``Framework.Physical.Edits.support]
  checkPass env [``witness] [``realize,``ChainCompare.caller] []

#print axioms physicalResult
#print axioms assistedResult

end Theseus.Tests.InferTurn
