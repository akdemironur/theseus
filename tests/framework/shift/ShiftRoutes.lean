import ShiftClients
import PrefixBinding
import Stable
import GeneralA
import GeneralB

/-! The two operation types, programs, public clients, exact charge
and destructor history stay fixed across all four methods. -/
namespace ShiftRoutes
open Theseus Combined ShiftClients

abbrev CompleteBA := Owner.Client.Complete Pair.clientBA 7 19 (history Native.ba.b)
abbrev CompleteAB := Owner.Client.Complete Pair.clientAB 7 19 (history Native.ab.b)

theorem aggregateB : DirectB.shifted.In Pair.ab 3 15 := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

/-- Rebuild against the aggregate and extend its reads to main. -/
theorem prefixA : Advance :=
  DirectA.realize (ShiftTest.aShifted.link Native.baChecked.link).found
theorem prefixB : Destroy :=
  DirectB.realize (PrefixBinding.extend aggregateB Native.abChecked.link)

/-- Instantiate the same generalized proof as for the single library. -/
theorem manualA : Advance := GeneralA.target
theorem manualB : Destroy := GeneralB.target

/-- The resolver supplies native reads to the same generalized proofs. -/
theorem stableA : Advance := GeneralA.applyTarget Pair.Stable.lookupA
theorem stableB : Destroy := GeneralB.applyTarget Pair.Stable.bindingB

/-- Reuse the original local proofs through the step simulation. -/
theorem transportA : Advance := Install.advanceBA
theorem transportB : Destroy := Install.destroyAB

theorem prefixBA : CompleteBA := linkBA prefixA
theorem prefixAB : CompleteAB := linkAB prefixB

theorem manualBA : CompleteBA := linkBA manualA
theorem manualAB : CompleteAB := linkAB manualB

theorem stableBA : CompleteBA := linkBA stableA
theorem stableAB : CompleteAB := linkAB stableB

theorem transportBA : CompleteBA := linkBA transportA
theorem transportAB : CompleteAB := linkAB transportB

#print axioms aggregateB
#print axioms prefixA
#print axioms prefixB
#print axioms prefixBA
#print axioms prefixAB
#print axioms manualA
#print axioms manualB
#print axioms manualBA
#print axioms manualAB
#print axioms stableA
#print axioms stableB
#print axioms stableBA
#print axioms stableAB
#print axioms transportA
#print axioms transportB
#print axioms transportBA
#print axioms transportAB
end ShiftRoutes
