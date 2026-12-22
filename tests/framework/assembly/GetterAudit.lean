import GetterResults
import BlocksResults
import CombinedResults
import tests.framework.KernelDeps

namespace ShiftedGetter
open Lean Theseus Framework Assembly Tests Combined Combined.Install
open ShiftTest (a)

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private def fieldRead (body : Stmt) : Option String := do
  let some (.expr (.cast _ _ (.member _ _ id))) :=
    (Occurrence.Node.stmt body).atPath [0,0,0] | none
  return id

/-- Preserve the current record table, slot, signature and method key.
    Replace the shifted member access with the original field identifier. -/
def stale : Program :=
  {Pair.clientBA with funcs := Pair.clientBA.funcs.modify 7 fun f =>
    {f with body := a.stmt f.body}}

theorem staleField :
    stale.records = Pair.clientBA.records ∧
    stale.funcs[7]? = some {getBA.fn with body := Accumulator.getDef.fn.body} ∧
    fieldRead getter.body = some a.old ∧ fieldRead getter.mapped = some a.new ∧
    ¬ a.Checked Pair.a stale getter 0 2 1 7 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro bad
  have eq : some a.old = some a.new :=
    congrArg (fun f => f.bind fun row => fieldRead row.body) bad.targetDecl
  exact ShiftTest.bothMoved.1 (Option.some.inj eq)

#print axioms staleField

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (fresh,old) in [(``shiftedGet,``observerBA),(``shiftedSpec,``specBA),
      (``complete,``Blocks.second),(``verified,``Blocks.verifiedBA),
      (``result,``Blocks.outcomeBA),(``trace,``Blocks.walkBA)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo fresh).type (← getConstInfo old).type do
      throwError "different endpoint at {fresh} and {old}"
    logInfo m!"{fresh} matches {old}"
  let direct := [``observerBA,``specBA,``advanceBA,``completeBA,``verifiedBA,``Blocks.second,
    ``Combined.exactBA,``Combined.walkBA_iff,``Blocks.verifiedBA,``Blocks.outcomeBA,``Blocks.walkBA,``ShiftTest.mapA,`LinkedShift]
  let banned := direct ++ [`Combined.Reachable,``Library.Execution.witness,`Theseus.run]
  let source := [``Accumulator.get,``Accumulator.advance]
  checkPass env [``localGet] (banned ++ [``enters,``mapped,``Pair.ba,``Pair.clientBA,
    ``Transport.method,``Accumulator.advance]) [``Accumulator.get,``Pair.a,``Logic.Indexed.heap.transport]
  checkPass env [``enters] (banned ++ source ++ [``mapped,``Transport.method,``Pair.ba,
    ``Pair.clientBA]) [``Transport.Region.Reads.field,``Transport.Region.Reads.cast,
      ``Transport.Region.jump,``Transport.Region.leave,``Transport.Region.barrier]
  checkPass env [``exactGet] (banned ++ [``Pair.ba,``Pair.clientBA,``mapped,``getBA,
      ``ShiftTest.a,``Accumulator.advance]) [``enters,``localGet,``Transport.method,
      ``Transport.segment,``Transport.Region.closed,``Transport.Region.embeds]
  let bindings := [``mapped,``Blocks.checked,``AssemblyOrigin.origins,``Joined.embeddings,
    ``Embeds.method,``Transport.Shift.Checked.link,``linked]
  checkPass env [``linked] (banned ++ source ++ [``Transport.method,``enters])
    (bindings ++ [``Pair.clientBA,``Native.baChecked])
  let path := [``localGet,``enters,``exactGet,``observer,``shiftedGet,``Transport.method,
    ``Transport.segment,``Transport.Region.closed,``Transport.Region.embeds,
    ``Accumulator.get,``inverseA,``Transport.Shift.involution]
  checkPass env [``shiftedGet] (banned ++ [``Blocks.step,``Accumulator.advance])
    (bindings ++ path)
  checkPass env [``verified] banned (bindings ++ path ++
    [``complete,``Native.clientBA,``shiftedSpec,``Blocks.step,``Blocks.toBA,``Blocks.advance,
     ``Transported.advance,``TransportSource.localA,``Accumulator.advance,``Combined.verify,
     ``Combined.observe,``Combined.cross,``Combined.cleanup])
  checkPass env [``staleField] (banned ++ source ++ [``linked,``mapped]) [``stale,``fieldRead]
  checkPass env [``Reachable.ba,``Reachable.walkBA] (direct ++ source ++ [`ShiftedGetter,
    ``Native.clientBA,``Transport.method]) [``Pair.clientBA]
  checkPass env [``result] direct [``verified,``Reachable.ba]
  checkPass env [``trace] direct [``complete,``Reachable.walkBA]

end ShiftedGetter
