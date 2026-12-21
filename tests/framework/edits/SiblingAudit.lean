import SiblingCount
import SiblingReset
import ReuseChecks
import tests.framework.KernelDeps

/-! Inhabited alternatives and a check of the final argument of each
embedded local proof. Neither edited parent imports this witness module. -/
noncomputable section
namespace Sibling
open Theseus Logic Library Framework Framework.Revalidate
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

namespace CountEdit
open Count Count.Replay Count.Witness

theorem changedKey :
    Rebuilt (exampleArgs 4 4) ∧
    ¬ Plan.Matches (world (exampleArgs 4 4) Pair.editA) (prior (exampleArgs 4 5)) := by
  have valid (y : Int) : Ready (exampleArgs 4 y) :=
    ⟨cursor 4 y,input 4 y,counter 4 y,initial,Nat.zero_lt_one⟩
  obtain ⟨⟨x,h,e,_,no⟩,_⟩ := parent _ _ (valid 5) (valid 4) (by decide)
  subst x
  exact ⟨h,no⟩

#print axioms changedKey
end CountEdit

namespace ResetEdit
open OwnerReset.Replay

def emptyArg : Args := ⟨BindingTest.start none,BindingTest.exampleSite,none⟩

theorem changedTarget :
    Transfer actual Pair.editB none 7 (word store) ∧
    Transfer actual Pair.editB incoming 3 [] ∧
    ¬ Plan.Matches (world actual Pair.editB) (prior emptyArg) := by
  have initial : inputs emptyArg := (BindingTest.ready none (.inl rfl)).supports
  have target : Unique.Target store (some 4) :=
    ⟨TransportWitness.payload,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨⟨x,h,e,_,no⟩,_⟩ := parent _ _ initial support (by decide)
  subst x
  exact ⟨h.2.1.1,h.2.1.2 4 17 target rfl,no⟩

#print axioms changedTarget
end ResetEdit
end Sibling
end

namespace Sibling.Audit
open Lean Theseus.Framework Theseus.Framework.Revalidate Theseus.Tests

private def embedded (env : Environment) (root : Name) (file : String) : CoreM Unit := do
  let some (.thmInfo th) := env.checked.get.find? root | throwError "missing parent {root}"
  let src : System.FilePath := ← getFileName
  let node ← ofExcept (ProofData.decode (← IO.FS.readFile (src.withFileName file)))
  let .lam _ _ (.lam _ _ body _) _ := th.value | throwError "missing binders"
  -- Replace the second binder by a fresh marker, including under nested
  -- binders. The first binder cannot match the marker even at a new depth.
  let marker := mkFVar (← mkFreshFVarId)
  let opened := body.instantiate1 marker
  let matchesNode (e : Expr) := e.isApp && e.appFn!.equal node
  unless (opened.find? matchesNode).isSome do throwError "missing retained node in {root}"
  if (opened.find? (fun e => matchesNode e && !e.appArg!.equal marker)).isSome then
    throwError "stale binder in {root}"
  logInfo m!"{root} contains {file} applied to the second binder"

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``Count.Replay.parent,``OwnerReset.Replay.parent,``Count.Replay.run,
    ``OwnerReset.Replay.both,`Count.Replay.exchanged,`OwnerReset.Replay.exchanged,
    `Observers,``ProofRecall.applyChecked,``ProofData.decode,``exercise]
  let common := [``Plan.Checked.exchange,``Plan.Checked.reopen,``Plan.Checked.use,
    ``Plan.Checked.revalidate,``Plan.coverage,``Plan.readBack,``Plan.Matches]
  for root in [``CountEdit.parent,``CountEdit.changedKey] do
    checkPass env [root] ([``Pair.editB,``ResetEdit.parent,``Count.Counter.increment] ++ blocked)
      (common ++ [``CountEdit.parent,``CountEdit.tape,``Count.Cursor.advance,
        ``Count.Counter.assign,``Count.Readable.compare,``Pair.a,``Pair.editA])
  for root in [``ResetEdit.parent,``ResetEdit.changedTarget] do
    checkPass env [root] ([``Pair.editA,``CountEdit.parent,``OwnerReset.Replace.dropOld] ++ blocked)
      (common ++ [``ResetEdit.parent,``ResetEdit.tape,``OwnerReset.Nested.enter,
        ``OwnerReset.Nested.body,``OwnerReset.Nested.teardown,``OwnerReset.Replay.destructor,
        ``OwnerReset.Replace.capture,``OwnerReset.Replace.dropSaved,``OwnerReset.Replace.assign,
        ``Pair.b,``Pair.editB])
  embedded env ``CountEdit.parent "count.dag.json"
  embedded env ``ResetEdit.parent "reset.dag.json"

end Sibling.Audit
