import tests.framework.AuditModules
import tests.framework.pure.ChecksumControls
import tests.framework.pure.DispatchChecksum
import RecurrenceCases

/-! Only the comparison imports all three proof arms. Compare the
entire quantified execution judgments, accounting for the opposite
declaration order of the independent point and iteration binders. -/
namespace Theseus.Tests.ChecksumAudit
open Lean Framework Framework.Recurrence ChecksumCertificate

#print axioms executed
#print axioms DispatchChecksum.executed
#print axioms RecurrenceCases.checksumStep
#print axioms Controls.noCounterLo
#print axioms Controls.noCounterHi
#print axioms Controls.noProductLo
#print axioms Controls.noProductHi
#print axioms Controls.noRelationLo
#print axioms Controls.noRelationHi
#print axioms Controls.staleCounter
#print axioms Controls.overflow

run_meta do
  let expected := (← getConstInfo ``executed).type
  unless ← Meta.isDefEq expected (← getConstInfo ``DispatchChecksum.executed).type do
    throwError "dispatcher execution statement changed"
  Meta.forallBoundedTelescope expected (some 2) fun args _ => do
    let #[k,u] := args | throwError "missing point or iteration binder"
    let recType ← Meta.inferType (mkApp2 (mkConst ``RecurrenceCases.checksumStep) u k)
    let swapped ← Meta.mkForallFVars args recType
    unless ← Meta.isDefEq expected swapped do
      throwError "recurrence execution statement changed"
  logInfo "Matched all three checksum executions after reordering the first two recurrence binders"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let common := [``RecurrenceSource.program,``Bound.apply,``Slots.execute,``Slots.Live.tick,
    ``Slots.Live.add,``Pair.preserve,``Int.mul_nonneg,``Int.mul_le_mul]
  let blocked := [`Theseus.Tests.DispatchChecksum,`Theseus.Tests.RecurrenceCases,
    `Theseus.Tests.RecurrenceControls,`Theseus.Framework.Dispatch,`Theseus.Framework.Pure.Hints]
  checkPass env [``executed] (`Theseus.Tests.ChecksumCertificate.Controls :: blocked)
    ([``linked,``safe,``premises,``productBounds,``countFits,``totalFits,``Pure.Linear.replay] ++ common)
  checkPass env [``countFits] (``totalFits :: blocked)
    [``Pure.Linear.replay,``rows,``countLo,``countHi]
  checkPass env [``totalFits] (``countFits :: blocked)
    [``Pure.Linear.replay,``rows,``totalLo,``totalHi]
  checkPass env [``DispatchChecksum.executed]
    [`Theseus.Tests.ChecksumCertificate,`Theseus.Tests.RecurrenceCases,``Pure.Linear.replay]
    ([``DispatchChecksum.linked,``DispatchChecksum.safe,``DispatchChecksum.formula] ++ common)
  checkPass env [``RecurrenceCases.checksumStep]
    [`Theseus.Tests.ChecksumCertificate,`Theseus.Tests.DispatchChecksum,``Pure.Linear.replay]
    ([``RecurrenceCases.updated,``RecurrenceCases.checksumSafe,``RecurrenceCases.checksumFormula] ++ common)
  checkModules env [`tests.framework.pure.ChecksumCertificate,`tests.framework.pure.ChecksumControls]
    blocked [``executed,``Controls.noCounterLo,``Controls.noCounterHi,``Controls.noProductLo,
      ``Controls.noProductHi,``Controls.noRelationLo,``Controls.noRelationHi,``Controls.staleCounter,
      ``Controls.overflow]
  logInfo "Independent checked dependency closures for all three execution proofs"

end Theseus.Tests.ChecksumAudit
