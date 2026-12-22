import StrideNumeric
import StrideAssisted
import StridePhysical
import StrideEffect
import StrideWitness
import PropagationControls
import tests.framework.AuditModules

/-! The caller reads the updated cursor after consuming the return value.
    The independent execution proof is used only for observations. -/
namespace Theseus.Tests.StrideClient
open Lean Logic Framework Framework.Propagation PropagationCases Remove StrideInput

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ordinary :
    answer 2 9 = 11 ∧ answer 11 9 = 11 ∧ answer (-4) 1 = 2 ∧
    answer 2147483644 2147483645 = 2147483647 ∧ Fits (2147483644 + 3) ∧
    integerOp .int "+" 2147483644 3 = .ok (.num 2147483647) := by
  refine ⟨by decide,by decide,by decide,by decide,?_,rfl⟩
  unfold Fits
  decide

theorem marginRequired :
    Fits 2147483645 ∧ Fits 2147483646 ∧ (2147483645 : Int) < 2147483646 ∧
    ¬ (2147483646 : Int) ≤ 2147483645 ∧ ¬ Fits (2147483645 + 3) ∧
    integerOp .int "+" 2147483645 3 = .error (.ub "signed integer overflow") := by
  refine ⟨?_,?_,by decide,by decide,?_,rfl⟩ <;> unfold Fits <;> decide

theorem wrongStride (f : Templates.Facts .stride) : ¬f.valid ⟨5,2,1,0⟩ := by
  intro h
  have bad : (2 : Nat) = 3*1 := (f.read h).stride
  contradiction

theorem noGhost (f : Templates.Facts .stride) : ¬f.valid ⟨1,0,1,0⟩ := by
  intro h
  have bad : (0 : Nat) = 3*1 := (f.read h).stride
  contradiction

def Observation := ∀ o, OutcomeOf program o ↔ o = .normal 22

theorem exactMain (safe : Main) : Observation :=
  fun _ => ⟨VerifiedMain.only safe, fun h => h.symm ▸ witness⟩

theorem wrongClamp : ¬ VerifiedMain program (· = 18) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 22 = .normal 18 := VerifiedMain.only bad witness
  cases clash

theorem staleCursor : ¬ VerifiedMain program (· = 13) (fun _ => False) := by
  intro bad
  have clash : Outcome.normal 22 = .normal 13 := VerifiedMain.only bad witness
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
  let old := [``Templates.Stride.rule,``Templates.Stride.automatic,``Templates.Stride.template,
    ``Templates.Stride.loop,``PropagationStride.rule,``PropagationStride.traverse,
    ``PropagationStride.inspect,``PropagationStride.add,``Templates.inferred,``Templates.same,
    ``witness,``Library.Execution.witness,``PropagationCases.checked,``PropagationCases.success]
  let consumer := [``caller,``prepare,``issued,``finish,``rebuild,``Indexed.wp_call2,``Indexed.issue_checked,
    ``Indexed.agreement,``Indexed.Rule.use]
  let shared := [``StrideClient.close,``linked,``Templates.Facts.init,``Templates.Facts.read,
    ``Templates.Facts.step,``Templates.Facts.stop,``InferStride.install,``InferStride.enter,``InferStride.walk,
    ``InferStride.leave,``InferStride.stepAt,``InferStride.checkGuard,``InferStride.annotated,
    ``Templates.Stride.annotated,``VC.Plan.run,``PropagationStride.guard,``PropagationStride.safe,
    ``Header.Linked.function,``Indexed.Rule.lift] ++ consumer
  let history := [``StrideHistory.ordered,``StrideHistory.append,``StrideHistory.frame]
  let direct := [``StrideHistory.hand,``StrideHistory.manual,``StrideHistory.fold]
  let assisted := [``StrideClient.generated,``StrideClient.withLog]
  let physical := [``projected,``StrideSchedule.ledger,``StrideSchedule.push,``StrideSchedule.frame,
    ``StrideSchedule.changes,``StrideSchedule.unchanged,``Physical.Edits.frame]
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
  let blocked := unrelated ++ exclusive ++ [``InferStride.install,``InferStride.walk,``StrideClient.close]
  checkModules env [`StrideCaller,`StridePublic] (old ++ blocked ++ [``linked]) consumer
  checkPass env [``witness] (blocked ++ consumer) [``Library.Execution.witness]
  checkPass env [``StrideClient.generated] (direct ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``List.foldl.eq_2,``List.reverse_cons,``List.append_assoc]
  checkPass env [``StrideHistory.manual] assisted [``List.rec,``List.reverse_cons,``List.append_assoc]
  for (main,op,result,used) in arms do
    let .thmInfo b ← getConstInfo op | throwError "missing operation {op}"
    let .thmInfo h ← getConstInfo main | throwError "missing call {main}"
    unless Kernel.isDefEqGuarded env {} b.type (mkConst ``InferStride.Linked) &&
        Kernel.isDefEqGuarded env {} h.type (mkConst ``Main) do
      throwError "wrong judgment for {main}"
    let .app f x := h.value.eta | throwError "missing operation installation for {main}"
    unless f.equal (mkConst ``StrideClient.close) && x.eta.equal (mkConst op) do
      throwError "wrong operation used by {main}"
    let path := used ++ (if main == ``physicalMain then physical else
      history ++ (if main == ``assistedMain then assisted else direct))
    let deny := (exclusive.filter fun n => !path.contains n) ++
      (unrelated.filter fun n => n != main && n != op)
    checkPass env [main] (old ++ deny) ([op] ++ shared ++ path)
    checkPass env [result] (deny.erase result) [main,``witness]
  checkPass env [``StrideSchedule.physicalCall] (old ++ unrelated ++ history)
    [``InferStride.walk,``InferStride.enter,``InferStride.leave,``StrideSchedule.ledger,``StrideSchedule.frame]
  checkPass env [``ordinary,``wrongStride,``marginRequired,``noGhost,``PropagationCases.source,
    ``PropagationControls.stalled,``PropagationControls.changedStride,``StrideHistory.wrongOrder,
    ``StrideSchedule.needLastCheck] unrelated []
  checkPass env [``wrongClamp,``staleCursor] unrelated [``witness]

#print axioms explicitResult
#print axioms templateResult
#print axioms physicalResult
#print axioms mathResult
#print axioms assistedResult
#print axioms rankResult
#print axioms invariantResult
#print axioms fieldsResult
#print axioms wrongClamp
#print axioms staleCursor
#print axioms marginRequired

end Theseus.Tests.StrideClient
