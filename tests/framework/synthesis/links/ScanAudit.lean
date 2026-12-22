import ScanNumeric
import ScanAssisted
import ScanFrame
import ScanWitness
import PhysicalReject
import PropagationControls
import tests.framework.AuditModules

/-! The independent witness arrives only after the eight caller proofs. -/
namespace Theseus.Tests.WindowClient
open Lean Library.Search Logic Framework PropagationCases Remove WalkInput

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def query := cpp_select% (Aggregate.parse program >>= Applications.SeekClient.request)

theorem selected :
    query.input.c = .int4 ∧ query.input.mode = .object ∧ query.probe = none ∧
    query.input.left = [7] ∧ query.input.xs = [3,7] ∧ query.input.right = [7] ∧
    query.input.key = 7 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem wrongMode : query.input.c ≠ .uint4 ∧ query.input.mode ≠ .raw := by
  rw [selected.1,selected.2.1]
  constructor <;> intro h <;> cases h

theorem ordinary :
    query.input.answer = 2 ∧ query.input.mode.slots query.input.key query.input.xs = 11 ∧
    query.input.mode.room query.input.xs.length = 15 ∧
    tests query.input.key query.input.xs = 7 ∧
    query.input.xs.drop (seek query.input.key query.input.xs) = [7] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem wrongWindow :
    seek query.input.key query.input.full = 0 ∧
    seek query.input.key query.input.full ≠ query.input.answer :=
  ⟨rfl,by rw [ordinary.1]; exact (by decide : 0 ≠ 2)⟩

theorem noGhost (f : Templates.Facts .scan) : ¬f.valid ⟨1,0,1,0⟩ := by
  intro h
  have bad : (0 : Nat) = 1*1 := (f.read h).stride
  contradiction

def Observation := ∀ o, OutcomeOf program o ↔ o = .normal 2

theorem exactMain (safe : VerifiedMain program (· = 2) (fun _ => False)) : Observation :=
  fun _ => ⟨VerifiedMain.only safe, fun h => h.symm ▸ witness⟩

theorem explicitResult : Observation := exactMain explicitMain
theorem templateResult : Observation := exactMain templateMain
theorem physicalResult : Observation := exactMain physicalMain
theorem mathResult : Observation := exactMain mathMain
theorem assistedResult : Observation := exactMain assistedMain
theorem rankResult : Observation := exactMain rankMain
theorem invariantResult : Observation := exactMain invariantMain
theorem fieldsResult : Observation := exactMain fieldsMain

theorem wholeArrayRejected : ¬ VerifiedMain program (· = 0) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 2 = .normal 0 := VerifiedMain.only bad witness
  cases clash

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``WhileSearch.scan,``Templates.Scan.scan,``Templates.Scan.automatic,
    ``Templates.Scan.template,``JointSearch.invoke,``PhysicalScan.generated,
    ``PhysicalScan.manualRank,``PhysicalScan.manualFields,
    ``Applications.Seek.Objects.dispatch,``Applications.Seek.Operations.traverse,
    ``InferScan.install,``InferScan.walk,``InferScan.math,``InferScan.fixed,``InferScan.explicitBody,
    ``InferScan.noRank,``InferScan.noInvariant,``InferScan.noFields,``Templates.inferred,
    ``Applications.SeekClient.verify,``Applications.SeekClient.callAt,``Spec.framed,``Spec.call,
    ``witness,``Library.Execution.witness,``query,``PropagationCases.checked,``PropagationCases.success]
  let consumer := [``caller,``WindowClient.single,``framed,``finishOne,``Indexed.Invocation.template2,
    ``values.split,``values.join,``Applications.SeekClient.start,``Applications.SeekClient.leave,
    ``Applications.SeekClient.convert,``Aggregate.close]
  let shared := [``WindowClient.close,``linked,``WindowClient.bind,``Templates.Facts.init,
    ``Templates.Facts.read,``Templates.Facts.step,``Applications.Seek.return_value,
    ``Applications.Seek.finish_call] ++ consumer
  let core := [``Skipped.provide,``Skipped.traverse,``Skipped.history,``Skipped.push,``Skipped.account,
    ``InferScan.roomAt,``InferScan.moveAt,``Templates.Scan.terminal,``VC.Plan.run]
  let auto := [``PhysicalScan.invoke,``PhysicalScan.count,``PhysicalScan.walk,
    ``Physical.Checked.advance,``Physical.Checked.stop,``Physical.Edits.frame]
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
  let manual := [``Skipped.manual,``Skipped.append]
  let assisted := [``Skipped.generated]
  let exclusive := all ++ fixed ++ [``explicitPart,``Templates.direct] ++ core ++ auto ++ manual ++ assisted
  let unrelated := arms.flatMap fun (main,op,result,_) => [main,op,result]
  let forbidden := old ++ unrelated ++ exclusive
  checkModules env [`ScanCaller,`ScanPublic] forbidden consumer
  checkPass env [``witness] (unrelated ++ consumer ++ exclusive) [``Library.Execution.witness]
  checkPass env assisted (manual ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``List.foldl.eq_2,``List.reverse_cons,``List.append_assoc]
  checkPass env manual assisted [``List.rec,``List.reverse_cons,``List.append_assoc]
  for (main,op,result,used) in arms do
    let .thmInfo b ← getConstInfo op | throwError "missing method {op}"
    let .thmInfo h ← getConstInfo main | throwError "missing call {main}"
    unless Kernel.isDefEqGuarded env {} b.type (← getConstInfo ``JointSearch.invoke).type &&
        Kernel.isDefEqGuarded env {} h.type (← getConstInfo ``explicitMain).type do
      throwError "wrong judgment for {main}"
    let .app f x := h.value.eta | throwError "missing method installation for {main}"
    unless f.equal (mkConst ``WindowClient.close) && x.eta.equal (mkConst op) do
      throwError "wrong operation used by {main}: {f} applied to {x}"
    let path := used ++ (if main == ``physicalMain then auto else
      core ++ (if main == ``assistedMain then assisted else manual))
    let blocked := (exclusive.filter fun n => !path.contains n) ++
      (unrelated.filter fun n => n != main && n != op)
    checkPass env [main] (old ++ blocked) ([op] ++ shared ++ path)
    checkPass env [result] (blocked.erase result) [main,``witness]
  checkPass env [``selected,``ordinary,``wrongWindow,``wrongMode,``Skipped.crossed,``Skipped.wrongOrder,
    ``noGhost,``PropagationCases.source,``PropagationControls.stalled,``PropagationControls.terminal,
    ``PhysicalScan.rejected,``PhysicalScan.wrongFinal] unrelated []
  checkPass env [``wholeArrayRejected] unrelated [``witness]

#print axioms explicitResult
#print axioms templateResult
#print axioms physicalResult
#print axioms mathResult
#print axioms assistedResult
#print axioms rankResult
#print axioms invariantResult
#print axioms fieldsResult
#print axioms wholeArrayRejected

end Theseus.Tests.WindowClient
