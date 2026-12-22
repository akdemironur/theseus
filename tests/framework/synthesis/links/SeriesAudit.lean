import SeriesNumeric
import SeriesAssisted
import SeriesPhysical
import SeriesEffect
import SeriesWitness
import PropagationControls
import tests.framework.AuditModules

/-! The caller reads the preserved bound after consuming the return value.
    The independent execution proof is used only for observations. -/
namespace Theseus.Tests.SeriesClient
open Lean Logic Framework Framework.Propagation PropagationCases Remove SeriesInput

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ordinary :
    answer 9 = 65 ∧ answer 8 = 40 ∧ answer 0 = 0 ∧ answer 50000 = 1874950000 ∧
    Fits (answer 50000) := by
  unfold Fits
  decide

theorem wrongOrder :
    let q := RecurrenceCases.series.pair
    (q.run RecurrenceCases.zero 5).y = 65 ∧
    ({q with timing := .updated}.run RecurrenceCases.zero 5).y = 95 :=
  ⟨rfl,rfl⟩

theorem marginRequired :
    let q := RecurrenceCases.series.pair
    let u := q.run RecurrenceCases.zero 26755
    u.x = 53510 ∧ Fits u.y ∧ ¬q.Safe u ∧
    integerOp .int "+" u.y (3*u.x+1) = .error (.ub "signed integer overflow") := by
  have atStep : RecurrenceCases.series.pair.run RecurrenceCases.zero 26755 =
      ⟨53510,2147436565⟩ :=
    RecurrenceCases.series.pair.unique (RecurrenceCases.series.pair.closed _ _) ⟨rfl,rfl⟩
  dsimp only
  rw [atStep]
  refine ⟨rfl,?_,?_,rfl⟩
  · unfold Fits; decide
  · intro h
    have bad : Fits 2147597096 := h.total
    unfold Fits at bad; omega

theorem underpaid {m out : Memory} (h : Indexed.Changes m out 3 (fun _ => False)) :
    ¬Indexed.Changes m out 2 (fun _ => False) := by
  intro wrong
  have one := h.size
  have two := wrong.size
  omega

theorem noGhost (f : Templates.Facts .series) : ¬f.valid ⟨1,0,1,0⟩ := by
  intro h
  have bad : (0 : Nat) = 2*1 := (f.read h).stride
  contradiction

def Observation := ∀ o, OutcomeOf program o ↔ o = .normal 74

theorem exactMain (safe : Main) : Observation :=
  fun _ => ⟨VerifiedMain.only safe, fun h => h.symm ▸ witness⟩

theorem updatedRejected : ¬ VerifiedMain program (· = 104) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 74 = .normal 104 := VerifiedMain.only bad witness
  cases clash

theorem roundedDown : ¬ VerifiedMain program (· = 49) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 74 = .normal 49 := VerifiedMain.only bad witness
  cases clash

theorem explicitResult : Observation := exactMain explicitMain
theorem templateResult : Observation := exactMain templateMain
theorem physicalResult : Observation := exactMain physicalMain
theorem mathResult : Observation := exactMain mathMain
theorem assistedResult : Observation := exactMain assistedMain
theorem rankResult : Observation := exactMain rankMain
theorem invariantResult : Observation := exactMain invariantMain
theorem fieldsResult : Observation := exactMain fieldsMain

set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Templates.Series.invocation,``Templates.Series.automatic,``Templates.Series.template,
    ``Templates.Series.traverse,``Templates.Series.call,``RecurrenceSeries.invocation,``RecurrenceSeries.call,
    ``RecurrenceSeries.traverse,``RecurrenceSeries.guard,``RecurrenceSeries.body,
    ``RecurrenceCases.seriesStep,``Templates.inferred,``Templates.same,
    ``witness,``Library.Execution.witness,``PropagationCases.checked,``PropagationCases.success]
  let consumer := [``caller,``prepare,``issued,``SeriesClient.finish,``restore,``Arguments.call1,
    ``Indexed.issue_checked,``Indexed.agreement,``Indexed.Rule.use]
  let shared := [``SeriesClient.close,``linked,``Templates.Facts.init,``Templates.Facts.read,
    ``Templates.Facts.step,``Templates.Facts.stop,``InferSeries.install,``InferSeries.call,``InferSeries.walk,
    ``InferSeries.stepAt,``InferSeries.checkGuard,``InferSeries.annotated,``RecurrenceCases.seriesSafe,
    ``Templates.Series.propagated,``Templates.Series.advance,``Templates.Series.recover,``Templates.Series.finish,
    ``VC.Plan.run,``RecurrenceActivation.invoke,``RecurrenceActivation.close,``RecurrenceActivation.frame,
    ``Recurrence.Input.execute,``Indexed.eval_increase,``Header.Linked.function,``Indexed.Rule.lift] ++ consumer
  let history := [``SeriesHistory.ordered,``SeriesHistory.append,``SeriesHistory.frame]
  let direct := [``SeriesHistory.hand,``SeriesHistory.manual,``SeriesHistory.fold]
  let assisted := [``SeriesClient.generated,``SeriesClient.withLog]
  let physical := [``projected,``SeriesSchedule.ledger,``SeriesSchedule.push,``SeriesSchedule.frame,
    ``SeriesSchedule.writesAt,``SeriesSchedule.outside,``SeriesSchedule.shape,``Physical.Edits.frame]
  let all := [``inferCap,``inferFields,``inferDrop]
  let cap := [``capStart,``capNext]
  let cols := [``fieldsStart,``fieldsNext]
  let fixed := cap ++ cols ++ [``manualDrop]
  let arms := [
    (``explicitMain,``explicitBody,``explicitResult,fixed ++ [``explicitPart]),
    (``templateMain,``templateBody,``templateResult,[``Templates.direct]),
    (``mathMain,``mathBody,``mathResult,all),
    (``physicalMain,``physicalBody,``physicalResult,all),
    (``assistedMain,``assistedBody,``assistedResult,all),
    (``rankMain,``rankBody,``rankResult,[``inferCap,``inferFields,``manualDrop]),
    (``invariantMain,``invariantBody,``invariantResult,cap ++ [``explicitPart,``inferFields,``inferDrop]),
    (``fieldsMain,``fieldsBody,``fieldsResult,cols ++ [``explicitPart,``inferCap,``inferDrop])]
  let exclusive := all ++ fixed ++ [``explicitPart,``Templates.direct] ++ history ++ direct ++ assisted ++ physical
  let unrelated := arms.flatMap fun (main,op,result,_) => [main,op,result]
  let blocked := unrelated ++ exclusive ++ [``InferSeries.install,``InferSeries.walk,``SeriesClient.close]
  checkModules env [`SeriesCaller,`SeriesPublic] (old ++ blocked ++ [``linked]) consumer
  checkPass env [``witness] (blocked ++ consumer) [``Library.Execution.witness]
  checkPass env [``SeriesClient.generated] (direct ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``List.foldl.eq_2,``List.reverse_cons,``List.append_assoc]
  checkPass env [``SeriesHistory.manual] assisted [``List.rec,``List.reverse_cons,``List.append_assoc]
  for (main,op,result,used) in arms do
    let .thmInfo b ← getConstInfo op | throwError "missing operation {op}"
    let .thmInfo h ← getConstInfo main | throwError "missing call {main}"
    unless Kernel.isDefEqGuarded env {} b.type (mkConst ``InferSeries.Linked) &&
        Kernel.isDefEqGuarded env {} h.type (mkConst ``Main) do
      throwError "wrong judgment for {main}"
    let .app f x := h.value.eta | throwError "missing operation installation for {main}"
    unless f.equal (mkConst ``SeriesClient.close) && x.eta.equal (mkConst op) do
      throwError "wrong operation used by {main}"
    let path := used ++ (if main == ``physicalMain then physical else
      history ++ (if main == ``assistedMain then assisted else direct))
    let deny := (exclusive.filter fun n => !path.contains n) ++
      (unrelated.filter fun n => n != main && n != op)
    checkPass env [main] (old ++ deny) ([op] ++ shared ++ path)
    checkPass env [result] (deny.erase result) [main,``witness]
  checkPass env [``SeriesSchedule.physicalCall] (old ++ unrelated ++ history)
    [``InferSeries.walk,``InferSeries.call,``SeriesSchedule.ledger,``SeriesSchedule.frame]
  checkPass env [``ordinary,``wrongOrder,``underpaid,``marginRequired,``noGhost,``PropagationCases.source,
    ``PropagationControls.stalled,``RecurrenceControls.staleStride,``SeriesHistory.wrongOrder,
    ``SeriesSchedule.missingSecond] unrelated []
  checkPass env [``SeriesSchedule.staleGeneration] unrelated [``Physical.Edits.support]
  checkPass env [``updatedRejected,``roundedDown] unrelated [``witness]

#print axioms explicitResult
#print axioms templateResult
#print axioms physicalResult
#print axioms mathResult
#print axioms assistedResult
#print axioms rankResult
#print axioms invariantResult
#print axioms fieldsResult
#print axioms updatedRejected
#print axioms roundedDown
#print axioms marginRequired

end Theseus.Tests.SeriesClient
