import ChecksumNumeric
import ChecksumAssisted
import ChecksumFrame
import ChecksumWitness
import ChainCompareControls
import PropagationControls
import tests.framework.AuditModules

/-! Compare each linked operation with the common cut, then introduce
the result witness at this boundary only. -/
namespace Theseus.Tests.SumClient
open Lean Logic Framework PropagationCases Remove SumInput RecurrenceCases

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def selected : Occurrence.At program ⟨``checksumDecl,[3]⟩ key checksumDecl.signature
    9 (.stmt checksum.loop) :=
  updated.origin.link SumClient.checked

theorem site :
    ((program.funcs[10]?).bind fun f => (Occurrence.Node.stmt f.body).atPath [7,0,0]) =
      some (.expr (call file)) ∧
    ((program.funcs[10]?).bind fun f => (Occurrence.Node.stmt f.body).atPath [7,0,0,0]) =
      some (.expr (field file)) := ⟨rfl,rfl⟩

theorem noGhost (f : Templates.Facts .checksum) : ¬f.valid ⟨1,0,1,0⟩ := by
  intro h
  have bad : (0 : Nat) = 1*1 := (f.read h).stride
  contradiction

def Observation := ∀ o, OutcomeOf program o ↔ o = .normal 34

theorem exactMain (safe : VerifiedMain program (· = 34) (fun _ => False)) : Observation :=
  fun _ => ⟨VerifiedMain.only safe, fun h => h.symm ▸ witness⟩

theorem explicitResult : Observation := exactMain explicitMain
theorem templateResult : Observation := exactMain templateMain
theorem physicalResult : Observation := exactMain physicalMain
theorem mathResult : Observation := exactMain mathMain
theorem assistedResult : Observation := exactMain assistedMain
theorem rankResult : Observation := exactMain rankMain
theorem invariantResult : Observation := exactMain invariantMain
theorem fieldsResult : Observation := exactMain fieldsMain

theorem wrongHead : ¬ VerifiedMain program (· = 71) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 34 = .normal 71 := VerifiedMain.only bad witness
  cases clash

theorem wrongChecksum : ¬ VerifiedMain program (· = 3) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 34 = .normal 3 := VerifiedMain.only bad witness
  cases clash

set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``ChainCompare.splitCall,``Templates.Checksum.invocation,``Templates.Checksum.automatic,
    ``Templates.Checksum.template,``Templates.Checksum.call,``Templates.Checksum.traverse,
    ``InvariantList.invocation,``InvariantList.call,``InvariantList.traverse,
    ``RecurrenceChecksum.invocation,``RecurrenceChecksum.call,``RecurrenceChecksum.traverse,
    ``RecurrenceChecksum.body,``RecurrenceChecksum.pairUnderNode,``PropagationChecksum.traverse,
    ``AuxiliaryCases.generated,``AuxiliaryChecksum.client,``AuxiliaryChecksum.restore,
    ``AuxiliaryChecksum.divide,``AuxiliaryChecksum.replay,``witness,``Library.Execution.witness,
    ``PropagationCases.checked,``PropagationCases.success,``Templates.inferred]
  let consumer := [``caller,``entry,``SumClient.handoff,``SumClient.compareResult,``SumClient.join,
    ``SumClient.restore,``Library.IntList.Caller.push_left,``Library.IntList.Caller.push_right,
    ``Library.IntList.Caller.early]
  let shared := [``SumClient.close,``install,``SumClient.release,``SumClient.linked,``SumClient.checked,
    ``Library.IntList.implementation,``SumProof.realize,``SumProof.execute,``SumProof.walk,
    ``SumProof.enter,``SumSteps.iteration,``SumSteps.setLinks,``SumSteps.checkedPair,
    ``SumSteps.checkGuard,``SumProof.memoryEq,``SumProof.chainEq,``SumProof.outside,
    ``Recurrence.Slots.execute,``checksumSafe,``updated,``VC.Plan.run,``VC.LoopSite.link,
    ``Templates.Checksum.advance,``Templates.Checksum.recover,``Templates.Checksum.retirement,
    ``ChainCompare.restore,``ChainCompare.divide,``ChainCompare.segment] ++ consumer
  let manual := [``SumProof.manualFrame]
  let auto := [``SumProof.inferredFrame,``SumProof.project,``InferTurn.changed,``InferTurn.updates,
    ``InferTurn.summary,``InferTurn.table,``InferTurn.bounded]
  let byHand := [``ChainCompare.byHand,``ChainCompare.carry]
  let assisted := [``SumClient.helper]
  let all := [``inferCap,``inferFields,``inferDrop]
  let cap := [``capStart,``capNext]
  let fields := [``fieldsStart,``fieldsNext]
  let fixed := cap ++ fields ++ [``manualDrop]
  let arms := [
    (``explicitMain,``explicitBody,``explicitResult,fixed ++ [``explicitPart]),
    (``templateMain,``templateBody,``templateResult,[``Templates.direct]),
    (``mathMain,``mathBody,``mathResult,all),
    (``physicalMain,``physicalBody,``physicalResult,all),
    (``assistedMain,``assistedBody,``assistedResult,all),
    (``rankMain,``rankBody,``rankResult,[``inferCap,``inferFields,``manualDrop]),
    (``invariantMain,``invariantBody,``invariantResult,cap ++ [``explicitPart,``inferFields,``inferDrop]),
    (``fieldsMain,``fieldsBody,``fieldsResult,fields ++ [``explicitPart,``inferCap,``inferDrop])]
  let exclusive := all ++ fixed ++ [``explicitPart,``Templates.direct] ++ manual ++ auto ++ byHand ++ assisted
  let unrelated := arms.flatMap fun (main,op,result,_) => [main,op,result]
  checkModules env [`ChecksumCaller,`ChecksumClient,`ChecksumPublic]
    (old ++ unrelated ++ exclusive ++ [``SumProof.realize,``Library.IntList.implementation,
      ``SumProof.execute,``SumClient.release,``ChainCompare.restore]) consumer
  checkPass env [``witness] (unrelated ++ consumer ++ exclusive ++ [``SumProof.execute])
    [``Library.Execution.witness]
  checkPass env assisted (old ++ byHand ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``AuxiliaryCases.relink.eq_2,``Segments.Shape.rows_append,``List.reverse_cons,``List.append_assoc]
  checkPass env byHand assisted [``List.rec,``List.reverse_cons,``List.append_assoc]
  checkPass env [``physicalBody] [``Library.IntList.Turn.writes] auto
  for (main,op,result,used) in arms do
    let .thmInfo b ← getConstInfo op | throwError "missing operation {op}"
    let .thmInfo h ← getConstInfo main | throwError "missing call {main}"
    unless Kernel.isDefEqGuarded env {} b.type (mkConst ``SumProof.LinkedCall) &&
        Kernel.isDefEqGuarded env {} h.type (← getConstInfo ``explicitMain).type do
      throwError "wrong judgment for {main}"
    let .app f x := h.value.eta | throwError "missing installation for {main}"
    unless f.equal (mkConst ``SumClient.close) && x.eta.equal (mkConst op) do
      throwError "wrong operation used by {main}"
    let path := used ++ (if main == ``physicalMain then auto else manual) ++
      (if main == ``assistedMain then assisted else byHand)
    let blocked := (exclusive.filter fun n => !path.contains n) ++
      (unrelated.filter fun n => n != main && n != op)
    checkPass env [main] (old ++ blocked) ([op] ++ shared ++ path)
    checkPass env [result] (blocked.erase result) [main,``witness]
  checkPass env [``site,``selected,``noGhost,``PropagationControls.overflow,``RecurrenceControls.wrongOrder,
    ``ChainCompare.stale,``ChainCompare.ordered,``ChainCompare.repeatedChild,
    ``SumProof.undercharge,``SumProof.missingReceiver,``SumProof.staleGeneration,``SumProof.preserve]
    unrelated [``Physical.Edits.support,``Physical.Edits.frame]
  checkPass env [``wrongHead,``wrongChecksum] unrelated [``witness]

#print axioms site
#print axioms explicitResult
#print axioms templateResult
#print axioms physicalResult
#print axioms mathResult
#print axioms assistedResult
#print axioms rankResult
#print axioms invariantResult
#print axioms fieldsResult
#print axioms wrongHead
#print axioms wrongChecksum

end Theseus.Tests.SumClient
