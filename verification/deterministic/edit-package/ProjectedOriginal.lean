import ProjectedOpen
import BridgeResults
import tests.framework.AuditModules

/-! Bind the opening and installed theorems to the initial expression.
    The edited expression has the same key and a different operand path. -/
namespace ProjectedOriginal
open Lean Theseus Theseus.Tests Theseus.Logic Theseus.Framework DerivedPair Combined.Native

set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

def atOperand (side : Nat) : Option (String × String) := do
  let .expr (.member i _ key) ←
      (Occurrence.Node.stmt ab.advance.fn.body).atPath [0,1,0,1,side,0] | none
  return (key,i.atLoc)

theorem original :
    Pair.clientAB.funcs[1]? = some ab.advance.fn ∧
    Pair.clientAB.funcs[15]? = some ab.destroy.fn ∧
    ab.advance.fn = Accumulator.advanceDef.fn ∧
    atOperand 0 = some (Accumulator.valueDef.field.id,
      "examples/deterministic/a/accumulator.hpp:12:13") ∧
    atOperand 1 = none :=
  ⟨abChecked.advanceAt,abChecked.destroyAt,rfl,rfl,rfl⟩

theorem application :
    Owner.Client.Complete Pair.clientAB 7 19 (projected.history ab.b) ∧
    atOperand 1 = none :=
  ⟨Consumer.installed,original.2.2.2.2⟩

theorem rejectEditedRead (key site : String) :
    atOperand 1 ≠ some (key,site) := by
  rw [original.2.2.2.2]
  exact nofun

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for mod in [`ProjectedEdit,`Reject,`Reselect,`PriorA,`BadClientAB] do
    if env.header.moduleNames.contains mod then throwError "edit input visible at the original link"
  let blocked := [`Edited,``Library.Execution.witness,``Consumer.witness,`Combined.Reachable,
    `InvokeCases.CombinedAB,`Combined.Native.clientAB,`Combined.Install.completeAB]
  checkPass env [``application] blocked
    [``Consumer.caller,``Consumer.installed,``original,``abChecked,``Combined.Install.specAB,
     ``Accumulator.Client.Single.stepRun,``Accumulator.update,``Combined.Install.destroyAB,
     ``LinkedShift.destroy,``TransportSource.localB,``OwnerDestroy.Ready.runBody,
     ``Framework.Transport.method,``Pair.clientAB,``Pair.ab,``Pair.a,``Pair.b]
  checkPass env [``rejectEditedRead] (``Consumer.installed :: blocked) [``original,``atOperand]

#print axioms original
#print axioms application
#print axioms rejectEditedRead
end ProjectedOriginal
