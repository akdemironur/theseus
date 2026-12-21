import DerivedCombined
import tests.framework.invoke.Combined
import tests.framework.invoke.Check

/-! Compare only after deriving the open consumer. The exact previously
    published result and history serve as independent checks. -/
namespace DerivedPair
open Lean Theseus Theseus.Logic Theseus.Tests Combined.Native
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem sameContract : projected.contract ab = InvokeCases.contract ab := rfl

theorem asPublished : InvokeCases.contract ab := Consumer.caller

theorem exactParameters : projected.result = 7 ∧ projected.slots = 19 ∧
    projected.history ab.b = [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,
      .entered ⟨⟨6,0⟩,0,ab.b.destroy⟩] := ⟨rfl,rfl,rfl⟩

/-- Capturing a declaration cannot be excused by preserving its position. -/
theorem captured :
    let changed := {projected with right := projected.left}
    decode (changed.body ab.a ab.b ab.ctor) = .error ["captured local"] := rfl

/-- Deleting the update changes both addresses even though the owner
    declarations and the transfer have not changed. -/
def shorter := {projected with counter := {projected.counter with tests := projected.counter.tests.tail}}

theorem staleCursor :
    decode (shorter.body ab.a ab.b ab.ctor) = .ok shorter ∧
    shorter.history ab.b ≠ projected.history ab.b ∧
    shorter.slots + 1 = projected.slots :=
  ⟨rfl,by decide +kernel,rfl⟩

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`CombinedDeclare,`CombinedTotal,`CombinedMethods,`CombinedRealization,`OwnerBindings,
      `CombinedWitness,`tests.framework.invoke.InstallCombined] do
    if env.header.moduleNames.contains m then throwError "provider or witness imported: {m}"
  checkPass env [``Consumer.caller]
    [`InvokeCases.CombinedAB,`InvokeCases.contract,`InvokeCases.entries,`Combined.test,
     `Combined.main,`Combined.total,`Combined.first,`Combined.second,`Combined.move,
     `Combined.Declare,`Combined.Native.abChecked,`Combined.Install,`Owner.Native,
     `Owner.Provider,`Accumulator.concrete,``Consumer.witness,``Library.Execution.witness]
    [``decode,``Shape.history,``Shape.cursor,``Owner.Client.disposed,``Combined.Started,
     ``InvokeCases.Sequence.update,``InvokeCases.Sequence.interleave,``InvokeCases.Sequence.observe,
     ``InvokeCases.Region.run,``InvokeCases.Region.close,``Owner.Client.send]

#print axioms sameContract
#print axioms asPublished
#print axioms exactParameters
#print axioms captured
#print axioms staleCursor
end DerivedPair
