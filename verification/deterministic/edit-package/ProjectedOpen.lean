import DerivedCombined
import tests.framework.PackageScope

/-! Check the projected contract and public closure on the edited input
    before any provider object is visible on the search path. -/
namespace ProjectedOpen
open Lean Theseus Theseus.Tests DerivedPair Combined.Native

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem parameters : projected.result = 7 ∧ projected.slots = 19 ∧
    projected.history ab.b = [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,
      .entered ⟨⟨6,0⟩,0,ab.b.destroy⟩] := ⟨rfl,rfl,rfl⟩

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let packages := [`AccumulatorPublic,`AccumulatorClient,`OwnerPublic,`OwnerClient,
    `OwnerLifetime,`CombinedClient,`CombinedBindings,`tests.framework.invoke.Region,
    `tests.framework.invoke.PairScope,`tests.framework.invoke.Cursor,`tests.framework.invoke.Compose,
    `tests.framework.KernelDeps,`tests.framework.AuditModules,`tests.framework.AuditParts,
    `tests.framework.PackageScope,`AB,`ClientAB,`BA,`ClientBA,`DerivedShape,`DerivedCombined]
  let external := env.header.moduleNames.toList.filter fun n =>
    ![`Init,`Lean,`Std,`Batteries,`Lake,`Qq,`Iris,`Theseus].any (·.isPrefixOf n)
  unless external.length == packages.length && packages.all external.contains do
    throwError "unexpected public visibility {external}"
  checkScope env packages
  let .thmInfo caller ← getConstInfo ``Consumer.caller | throwError "absent caller"
  let claim := mkApp3 (mkConst ``Shape.contract) (mkConst ``projected)
    (mkConst ``Pair.clientAB) (mkConst ``ab)
  unless Kernel.isDefEqGuarded env {} caller.type claim do throwError "changed open contract"
  checkPass env [``Consumer.caller] [`InvokeCases.CombinedAB,`Combined.Declare,
    `Combined.Native.abChecked,`Combined.Install,`Owner.Native,`Owner.Provider,`Accumulator.concrete,
    ``Consumer.witness,``Library.Execution.witness,``Pair.clientBA,``Pair.ba]
    [``DerivedPair.decode,``Shape.cursor,``Shape.history,``Shape.requireOwners,
     ``Combined.Started,``InvokeCases.Sequence.update,``InvokeCases.Sequence.interleave,
     ``InvokeCases.Sequence.observe,``InvokeCases.Region.close,``Owner.Client.send]

#print axioms parameters
end ProjectedOpen
