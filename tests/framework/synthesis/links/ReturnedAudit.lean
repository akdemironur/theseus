import ReturnedCells
import EraseHelperControls
import tests.framework.KernelDeps

namespace Theseus.Tests.InferWipe.Returned
open Lean Framework Framework.Physical Logic Logic.Indexed TraceBuffer

theorem exactResult (o : Outcome) : OutcomeOf Erase.program o ↔ o = .normal 17 :=
  ⟨VerifiedMain.only client,fun h => h.symm ▸ EraseHelper.witness⟩

theorem wrongGeneration {c : Buffer.Input} {out : Memory} {xs : List Int} {b : Block}
    (present : c.caller.blocks[c.base.block]? = some (some b)) (stale : c.gen ≠ b.generation)
    (nonempty : 0 < xs.length) : ¬ Report c xs out := by
  intro report
  have hasWrite : (c.base,c.gen) ∈ writes (bill c xs) := by
    unfold bill scheduled
    rw [Layout.next (j := 0) nonempty,Layout.ops]
    simp [writes]
  obtain ⟨_,seen,g⟩ := report.exact.support (.inr hasWrite)
  cases Option.some.inj (Option.some.inj (seen.symm.trans present))
  exact stale g.symm

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

/-- The outside proof cannot lend a second permission for a touched
cell. A distinct generation label cannot partition exclusive access. -/
theorem overlap (γ : GName) (a : Addr) (g h : Nat) :
    slice γ a g (List.replicate 3 0) ∗ slice γ (advance a 1) h [0] ⊢ False := by
  refine (slice.disjoint (i := 1) (j := 0) (by decide) (by decide)).trans ?_
  iintro %bad
  exact (bad rfl).elim

end

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Erase.clearAll,``Erase.oneMore,``Templates.Erase.clear,
    ``Templates.Erase.automatic,``Templates.Erase.template,
    ``InferWipe.run,``InferWipe.realize,``Layout.completed,``Layout.execute,``Layout.storeAt,
    ``EraseHelper.realize,``EraseHelper.byHand,``EraseHelper.bySearch,
    ``EraseHelper.witness,``Library.Execution.witness,``Buffer.implement,``Buffer.Runs.write]
  let path := [``checked,``execute,``Run.loop,``Run.decrease,``Run.write,``dataStep,
    ``Buffer.Frame.write,``Buffer.Frame.leave,``Buffer.Values.atIndex,``slice.update,
    ``eval_assign,``implement,``retire,``returned,``Edits.frame,``Buffer.invoke,``Buffer.leave,
    ``Layout.advanceData,``Layout.next,``addWrite,``Templates.Erase.advance,
    ``Remove.inferCap,``Remove.inferFields,``Remove.inferDrop]
  let .thmInfo original ← getConstInfo ``Erase.clearAll | throwError "missing reference"
  let .thmInfo restored ← getConstInfo ``body | throwError "missing public proof"
  unless Kernel.isDefEqGuarded env {} original.type restored.type do
    throwError "contract changed"
  let .thmInfo main ← getConstInfo ``client | throwError "missing client"
  unless main.value.eta.equal (mkApp (mkConst ``EraseHelper.caller) (mkConst ``body)) do
    throwError "the original client did not receive the new proof"
  checkPass env [``client] old (path ++ [``EraseHelper.caller,``body,``forget])
  checkPass env [``frame] (old ++ [``body,``client]) (path ++ [``receipt,``touches,``zeroCost])
  checkPass env [``wrongGeneration] old [``Edits.support]
  checkPass env [``EraseHelper.witness] [``execute,``client,``EraseHelper.caller] [``Library.Execution.witness]

#print axioms exactResult
#print axioms wrongGeneration
#print axioms overlap
end Theseus.Tests.InferWipe.Returned
