import EraseAssisted
import EraseNumeric
import ErasePhysical
import EraseHelperControls
import tests.framework.KernelDeps

namespace Theseus.Tests.InferWipe
open Lean Logic Logic.Indexed Framework Remove

theorem exactMain (proof : Main) (o : Outcome) : OutcomeOf _root_.Erase.program o ↔ o = .normal 17 :=
  ⟨VerifiedMain.only proof,fun h => h.symm ▸ EraseHelper.witness⟩

theorem assistedResult (o : Outcome) : OutcomeOf _root_.Erase.program o ↔ o = .normal 17 :=
  exactMain assistedMain o

theorem scheduledResult (o : Outcome) : OutcomeOf _root_.Erase.program o ↔ o = .normal 17 :=
  exactMain physicalMain o

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

/-- The very first write has run. The middle cell cannot also be retained
by the outer frame, regardless of the second ticket's generation. -/
theorem overlap (γ : GName) (a : Addr) (g h : Nat) :
    slice γ a g (Layout.data [3,3,5] 2) ∗ slice γ (advance a 1) h [3] ⊢ False := by
  refine (slice.disjoint (i := 1) (j := 0) (by decide) (by decide)).trans ?_
  iintro %bad
  exact (bad rfl).elim

end

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Erase.clearAll,``Erase.oneMore,``Erase.remaining,
    ``Templates.Erase.clear,``Templates.Erase.automatic,``Templates.Erase.template,
    ``EraseHelper.byHand,``EraseHelper.bySearch,``EraseHelper.byLibrary,
    ``EraseHelper.realize,``EraseHelper.generated,``EraseHelper.library,
    ``EraseHelper.witness,``Library.Execution.witness,``EraseHelper.sameData,``EraseHelper.oldStep]
  let shared := [``EraseHelper.caller,``run,``Templates.Erase.init,``Templates.Erase.advance,
    ``Buffer.implement,``Buffer.Runs.write,``Erase.target,``Erase.program]
  let fold := [``realize,``EraseHelper.model,``EraseHelper.write,``EraseHelper.newest]
  let handProof := [``EraseHelper.manual,``EraseHelper.fold]
  let schedule := [``Layout.model,``Layout.data,``Layout.applyWrites,``Layout.indices,
    ``Layout.next,``Layout.advanceData,``Layout.result,``Invoke.suffix]
  let numeric := [``inferCap,``inferFields,``inferDrop]
  let cap := [``capStart,``capNext]
  let fields := [``fieldsStart,``fieldsNext]
  let fixed := cap ++ fields ++ [``manualDrop]
  let arms := [
    (``explicitMain,``explicitBody,fixed ++ [``explicitPart]),
    (``templateMain,``templateBody,[``Templates.direct]),
    (``mathMain,``mathBody,numeric),
    (``rankMain,``rankBody,[``inferCap,``inferFields,``manualDrop]),
    (``invariantMain,``invariantBody,cap ++ [``explicitPart,``inferFields,``inferDrop]),
    (``fieldsMain,``fieldsBody,fields ++ [``explicitPart,``inferCap,``inferDrop]),
    (``physicalMain,``physicalBody,numeric),
    (``assistedMain,``assistedBody,numeric)]
  let exclusive := numeric ++ fixed ++ [``Templates.direct,``explicitPart,``helper] ++
    fold ++ handProof ++ schedule
  for (main,op,used) in arms do
    let path := used ++ (if main == ``physicalMain then schedule else
      fold ++ (if main == ``assistedMain then [``helper] else handProof))
    let other := (arms.flatMap fun (m,b,_) => [m,b]).filter fun n => n != main && n != op
    let .thmInfo h ← getConstInfo main | throwError "missing caller {main}"
    let .thmInfo b ← getConstInfo op | throwError "missing body {op}"
    unless Kernel.isDefEqGuarded env {} b.type (← getConstInfo ``Erase.clearAll).type &&
        Kernel.isDefEqGuarded env {} h.type (← getConstInfo ``EraseHelper.generatedMain).type do
      throwError "different public judgment for {main}"
    let .app f x := h.value.eta | throwError "missing caller application"
    unless f.equal (mkConst ``EraseHelper.caller) && x.eta.equal (mkConst op) do
      throwError "caller did not consume {op}"
    checkPass env [main] (old ++ other ++ (exclusive.filter fun n => !path.contains n))
      ([op] ++ shared ++ path)
  checkPass env [``helper] (old ++ handProof ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``List.foldl.eq_2,``List.replicate_succ',``List.append_assoc]
  checkPass env [``Layout.completed] (old ++ [``run])
    [``Layout.execute,``Layout.storeAt,``Layout.next,``Layout.data,``Physical.Edits.frame]
  checkPass env [``Layout.changedGeneration] [``Layout.completed] [``Physical.Edits.support]
  checkPass env [``EraseHelper.witness] [``EraseHelper.caller,``run] [``Library.Execution.witness]

#print axioms overlap
#print axioms assistedResult
#print axioms scheduledResult

end Theseus.Tests.InferWipe
