import HistoryInstall
import HistoryOperator
import HistoryDestructor
import HistoryCount
import tests.framework.KernelDeps

namespace History.Audit
open Lean Theseus.Tests Theseus.Framework Theseus.Framework.Revalidate

/-- Both branches have concrete inputs, including the renamed source
parameter and the exact new location of the counter update. -/
theorem one (x y : Int) :
    Count.Replay.Iteration
      ⟨Count.Witness.site,Count.Witness.start x y,0,0,x,y,Count.Witness.iterator,Count.Witness.zero⟩
      Pair.histBind Count.Replay.History.current :=
  (Count.Replay.History.renamed _ ⟨Count.Witness.cursor x y,Count.Witness.input x y,
    Count.Witness.counter x y,Count.Witness.initial,Nat.zero_lt_one⟩).2.2

private def argsOf (e : Expr) (n : Name) (k : Nat) : Except String (Array Expr) := do
  unless e.isAppOfArity n k do throw s!"expected {n}/{k}"
  return e.getAppArgs

private def pairBody (e : Expr) : Except String Expr := do
  let .lam _ _ (.lam _ _ body _) _ := e | throw "missing conjunction binders"
  return body

private def retained (e : Expr) : Except String String := do
  let .lam _ _ (.lam _ _ (.letE _ t v next _) _) _ := e | throw "missing local proof"
  unless t.isAppOfArity ``Plan.Checked 5 && v.isApp && v.appFn!.isLambda &&
      v.appArg!.equal (mkBVar 1) do throw "unexpected proof application"
  let .letE _ _ now proof _ := next | throw "missing current match"
  unless now.isAppOfArity ``Plan.Matches.mk 8 do throw "missing current evidence"
  let outer ← argsOf proof ``And.casesOn 5
  let args ← argsOf outer[3]! ``Plan.Checked.use 9
  unless args[6]!.equal (mkBVar 1) && args[7]!.equal (mkBVar 0) &&
      args[8]!.equal (mkBVar 2) do throw "detached revalidation"
  let inner ← argsOf (← pairBody outer[4]!) ``And.casesOn 5
  unless inner[3]!.equal (mkBVar 0) do throw "detached checked result"
  let .letE _ _ result out _ ← pairBody inner[4]! | throw "missing restored proof"
  let first ← argsOf out ``And.intro 4
  let second ← argsOf first[3]! ``And.intro 4
  unless result.equal (mkBVar 0) && second[2]!.equal (mkBVar 4) do
    throw "detached agreement or restoration"
  let split ← argsOf second[3]! ``dite 5
  let .lam _ _ skip _ := split[4]! | throw "missing miss case"
  let rewrite ← argsOf skip ``Eq.mpr 4
  let miss ← argsOf rewrite[3]! ``And.intro 4
  let edge ← argsOf miss[2]! ``Count.Replay.Miss.branch 6
  unless edge[2]!.equal (mkBVar 1) && edge[3]!.equal (mkBVar 0) &&
      edge[4]!.isConstOf ``Pair.histBind && edge[5]!.isConstOf ``Count.Replay.History.branch do
    throw "detached miss branch"
  ProofData.encode v.appFn!

-- Substitute the proof into its only use but keep the unused local
-- binding. The kernel still accepts this term at the same type.
private def detach (e : Expr) : Except String Expr := do
  let .lam a s (.lam b t (.letE n k v tail flag) j) i := e | throw "missing proof binding"
  let other := (tail.instantiate1 v).liftLooseBVars 0 1
  return .lam a s (.lam b t (.letE n k v other flag) j) i

set_option maxHeartbeats 14000000 in
run_meta do
  let env ← getEnv
  let .thmInfo root ← getConstInfo ``Count.Replay.History.renamed | throwError "missing parent"
  let body ← ofExcept (ProofData.decode (← ofExcept (ProofData.encode root.value)))
  let src : System.FilePath := ← getFileName
  unless (← ofExcept (retained body)) == (← IO.FS.readFile (src.withFileName "count.dag.json")) do
    throwError "different local proof"
  let detached ← ofExcept (detach body)
  let .ok ty := Kernel.check env {} detached | throwError "ill-typed control"
  unless ← Lean.Meta.isDefEq ty root.type do throwError "control changed type"
  let .error "detached revalidation" := retained detached
    | throwError "accepted unused local proof"
  let unrelated := [``Pair.editA,``Pair.editB,``OwnerReset.Replay.parent,``Count.Replay.parent]
  checkPass env [``one] (unrelated ++ [``Count.Counter.increment,``Count.Counter.assign])
    [``Count.Replay.History.renamed,``Count.Replay.History.site,``Pair.histBind,
     ``Plan.Checked.use,``Plan.Checked.revalidate,``Plan.coverage,``Count.Readable.compare,
     ``Count.Cursor.advance,``Theseus.Logic.Eval.preinc]
  checkPass env [``Count.Replay.History.relocated] unrelated
    [``Pair.histBind,``Pair.histMove,``Plan.Matches,``focus]
  checkPass env [``Operator.transitive,``Operator.distinguish] unrelated
    [``Pair.histMove,``Pair.histCompare,``Theseus.binaryOp,``Binding.Holds,``Plan.capture]
  checkPass env [``OwnerReset.Replay.History.changed,``OwnerReset.Replay.History.relocation] unrelated
    [``Pair.histLayout,``Pair.histDrop,``OwnerReset.Replay.destructor,``Plan.Matches,``Binding.Holds]
  checkPass env [``Maintenance.twice] [`Pair,`Observers,`Count,`OwnerReset,`Accumulator,`OwnerDestroy] []
  checkPass env [``accumulator] (unrelated ++ [``Observers.Store.originalA,``Pair.histLayout,
    ``Pair.histDrop,``Count.Replay.History.renamed])
    [``Maintenance.twice,``Observers.Store.carryA,``Pair.histBind,``Pair.histMove,``Pair.histCompare]
  checkPass env [``owner] (unrelated ++ [`Observers.Store,``OwnerDestroy.destroyRule,``Pair.histCompare])
    [``Maintenance.twice,``Pair.histLayout,``Pair.histDrop,``shiftedRule,``movedRead,
      ``Observers.Selected.observe]

#print axioms one
end History.Audit
