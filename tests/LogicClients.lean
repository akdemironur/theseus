import Theseus.Framework.Automatic.Inside
import Theseus.Framework.DiscoverFailure
import Theseus.Framework.EmptyMode
import Theseus.Framework.MutableBridge
import Theseus.Framework.ScalarPack
import Theseus.Framework.JointLoop
import Theseus.Framework.Transport
import Theseus.Framework.Revalidate
import Theseus.Framework.Pure
import Theseus.Framework.Automatic.Series
import Theseus.Framework.Automatic.ScalarMode
import Theseus.Framework.Automatic.Mode
import Theseus.Library.Concurrent.FifoClient
import Theseus.Library.Concurrent.CellClient
import Theseus.Library.Mini.Client
import Theseus.Library.Mini.HistoryClient
import Theseus.Library.Mini.HistoryExchange
import Theseus.Library.Mini.FailureObserved
import Theseus.Library.Tutorial.Client
import Theseus.Library.Ring.MixedSources
import Theseus.Library.Ring.MixedHistory
import Theseus.Library.Mini.ClientStart
import Theseus.Library.Mini.ClientTests
import Theseus.Library.Mini.ClientSave
import Theseus.Library.Mini.RelocateAPI
import Theseus.Library.RefArray.Client
import Theseus.Library.Ring.History
import Theseus.Library.Mini.GrowAPI
import Theseus.Library.Mini.TrackedMoveAPI
import Theseus.Library.RefArray.Trace
import Theseus.Library.Ring.IteratorCreation
import Theseus.Library.Mini.GrowModel
import Theseus.Library.RefArray.Model
import Theseus.Library.Mini.GrowthAPI
import Theseus.Library.Mini.MoveAPI
import Theseus.Library.Ring.IteratorContract
import Theseus.Library.Mini.AppendAPI
import Theseus.Library.Mini.DestroyAPI
import Theseus.Library.Search.Client
import Theseus.Library.Ring.LiteralPush
import Theseus.Library.Mini.TrackedCreate
import Theseus.Library.Mini.RemoveAPI
import Theseus.Library.Search.Contract
import Theseus.Library.Ring.Client
import Theseus.Library.Mini.Create
import Theseus.Library.Mini.NoGrowth
import Theseus.Library.Mini.TrackedAPI
import Theseus.Library.Mini.PlanAPI
import Theseus.Library.Mini.Read
import Theseus.Library.Unique.Client
import Theseus.Library.IntList.Client
import Theseus.Library.IntList.Trace
import Theseus.Library.Dynamic.Client
import Theseus.Library.Queue.ClientA
import Theseus.Library.Queue.ClientB
import Theseus.Library.Queue.Frame
import Theseus.Library.Reverse.Client
import Theseus.Library.Reverse.ClientGenerated
import Lean
import Theseus.Framework
import Theseus.Logic
import Theseus.Logic.CounterClient
import Theseus.Logic.CounterMain
import Theseus.Logic.LoopClient
import Theseus.Logic.Reference
import Theseus.Logic.RestoreClient

/- Verify the abstract clients before building the implementation modules.
A cached object file for a proof cannot make that proof available here. -/
open Lean Theseus Theseus.Logic

run_cmd do
  let env ← getEnv
  for name in [`Theseus.Applications.award, `Theseus.Applications.penalty,
               `Theseus.Applications.increment, `Theseus.Applications.reference_bump,
               `Theseus.Applications.bump_spec, `Theseus.Applications.prefixIncrement,
               `Theseus.Applications.implementationVerified] ++
              [`Theseus.Library.Concurrent.Cell.verified, `Theseus.Library.Concurrent.Cell.implementation,
               `Theseus.Library.Concurrent.Cell.program, `Theseus.Library.Concurrent.program,
               `Theseus.Library.Concurrent.FIFO.verified, `Theseus.Library.Concurrent.FIFO.Witness.one,
               `Theseus.Library.Concurrent.Scheduler.run, `Theseus.Library.Queue.certified,
               `Theseus.Library.Mini.implementation, `Theseus.Library.Mini.History.implementation,
               `Theseus.Library.Mini.historyProgram, `Theseus.Library.Mini.History.witness,
               `Theseus.Library.Tutorial.library, `Theseus.Library.Tutorial.implementation,
               `Theseus.Library.Tutorial.program, `Theseus.Library.Tutorial.more,
               `Theseus.Library.Mini.Push.implementation, `Theseus.Library.Mini.Reserve.implementation,
               `Theseus.Library.Mini.Relocate.implementation, `Theseus.Library.Mini.clientEntry,
               `Theseus.Library.Ring.verifiedWeighted, `Theseus.Library.Ring.weighted_iff,
               `Theseus.Library.Mini.Grow.implementation, `Theseus.Library.Mini.Tracked.Transfer.assignment,
               `Theseus.Library.Mini.Tracked.Transfer.constructor, `Theseus.Library.Ring.api,
               `Theseus.Library.Ring.window, `Theseus.Library.Ring.implementation,
               `Theseus.Library.RefArray.verifiedNumbers, `Theseus.Library.RefArray.verifiedObjects,
               `Theseus.Library.Mini.LocalPlan.construct, `Theseus.Library.Mini.LocalTracked.construct,
               `Theseus.Library.Mini.Grow.attempt, `Theseus.Library.Ring.IteratorResult.endpoint,
               `Theseus.Library.Ring.IteratorResult.iterators, `Theseus.Library.RefArray.generic,
               `Theseus.Library.RefArray.implementation, `Theseus.Library.RefArray.algorithm,
               `Theseus.Library.Mini.Growth.constructor, `Theseus.Library.Mini.Transfer.assignment,
               `Theseus.Library.Mini.Transfer.constructor, `Theseus.Library.Mini.Copy.loop,
               `Theseus.Library.Ring.iteratorOps, `Theseus.Library.Ring.iterator, `Theseus.Library.Ring.at_ref,
               `Theseus.Library.RefArray.library, `Theseus.Library.RefArray.linked, `Theseus.Library.RefArray.operations,
               `Theseus.Library.Mini.Append.implementation, `Theseus.Library.Mini.destructor,
               `Theseus.Library.Mini.planDestructor, `Theseus.Library.Mini.Append.success,
               `Theseus.Library.Ring.construct_spec, `Theseus.Library.Ring.destroy_spec, `Theseus.Library.Ring.attached,
               `Theseus.Library.Search.verifiedPointer, `Theseus.Library.Search.verifiedCursor,
               `Theseus.Library.Mini.Tracked.create_rule, `Theseus.Library.Mini.removals, `Theseus.Library.Mini.clear,
               `Theseus.Library.Search.implementation, `Theseus.Library.Search.generic, `Theseus.Library.Search.library,
               `Theseus.Library.Search.Raw.run, `Theseus.Library.Search.Objects.run, `Theseus.Library.Search.linked,
               `Theseus.Library.Ring.operations, `Theseus.Library.Ring.concrete,
               `Theseus.Library.Ring.library, `Theseus.Library.Ring.push_spec, `Theseus.Library.Ring.pop_spec,
               `Theseus.Library.Ring.representation, `Theseus.Library.Ring.window, `Theseus.Library.Ring.weighted,
               `Theseus.Library.Mini.noGrowth, `Theseus.Library.Mini.constructor,
               `Theseus.Library.Mini.Tracked.delete_rule, `Theseus.Library.Mini.Tracked.concrete,
               `Theseus.Library.Mini.concretePlan, `Theseus.Library.Mini.charge_rule,
               `Theseus.Library.Mini.observers, `Theseus.Library.Mini.library, `Theseus.Library.Mini.program,
               `Theseus.Library.IntList.verified, `Theseus.Library.IntList.witness,
               `Theseus.Library.IntList.program, `Theseus.Library.IntList.library,
               `Theseus.Library.IntList.concrete, `Theseus.Library.IntList.implementation, `Theseus.Library.IntList.invoke_spec,
               `Theseus.Library.Unique.verifiedA, `Theseus.Library.Unique.witnessA,
               `Theseus.Library.Unique.verifiedB, `Theseus.Library.Unique.witnessB,
               `Theseus.Library.Unique.implementation, `Theseus.Library.Unique.concrete, `Theseus.Library.Unique.assign_spec,
               `Theseus.Library.Unique.Source.get, `Theseus.Library.Unique.programA,
               `Theseus.Library.Unique.programB, `Theseus.Library.Unique.Layout,
               `Theseus.Library.Unique.library, `Theseus.Library.Dynamic.program, `Theseus.Library.Dynamic.library,
               `Theseus.Library.Dynamic.witness, `Theseus.Library.Dynamic.reverse_spec,
               `Theseus.Library.Dynamic.rollbackProgram, `Theseus.AllocationTrace.record,
               `Theseus.Library.Queue.implementation, `Theseus.Library.Queue.concrete,
               `Theseus.Library.Queue.clientA, `Theseus.Library.Queue.clientB,
               `Theseus.Library.Queue.witnessA, `Theseus.Library.Queue.witnessB,
               `Theseus.Library.Queue.Ready, `Theseus.Library.Queue.library,
               `Theseus.Library.Queue.Source.push, `Theseus.Library.Queue.Layout,
               `Theseus.Library.Reverse.implementation, `Theseus.Library.Reverse.witness,
               `Theseus.Library.Reverse.program, `Theseus.Library.Reverse.spec,
               `Theseus.Logic.bump_body, `Theseus.Logic.prefix_body,
               `Theseus.Logic.Counter.ctor_spec, `Theseus.Logic.Counter.inc_spec,
               `Theseus.Logic.Counter.read_spec, `Theseus.Logic.Guard.attempt_body,
               `Theseus.Logic.reference_verified, `Theseus.Logic.restore_exact,
               `Theseus.Logic.bumpMany_witness] do
    if env.contains name then throwError "Implementation or witness {name} visible to clients"

#check Library.Unique.Destroy.leave
#check Library.Unique.Flow.exactly_once
#check Library.Unique.Caller.moves
#check Library.Unique.Client.callerA
#check Library.Unique.Client.callerB
#check Library.Unique.Caller.take
#check Library.IntList.Client.verify
#check Library.IntList.Trace.run
#check Library.IntList.History.no_orphans
#check Library.Unique.Reset.fresh
#check Library.Unique.View.borrow
#check Library.Unique.Assign
#check Library.Unique.SelfAssign
#check Indexed.heap.exchange
#check Library.Dynamic.Client.verify
#check Library.Queue.ClientA.caller
#check Library.Queue.ClientB.caller
#check Library.Queue.Spec.push_frame
#check Library.Queue.Spec.pop_frame
#check Library.Reverse.Client.caller
#check Library.Reverse.Client.generated
#check many_spec
#check many_client
#check reference_client
#check Counter.advance_client
#check Counter.main_client
#check restore_client

-- Same complete proof, with just the requested source function changed.
example : True := by
  have _valid : cpp_ref reference "bump" [40 ↦ 41] returns 41 := by
    cpp_function
    cpp_store
    · cpp_range
    cpp_return <;> rfl
  fail_if_success
    have _invalid : cpp_ref reference "wrong" [40 ↦ 41] returns 41 := by
      cpp_function
      cpp_store
      · cpp_range
      cpp_return <;> rfl
  trivial

#check Library.Ring.Client.roundtrip
#check Library.Ring.Client.overwrite
#check Library.Mini.Constructor.use
#check Library.Mini.NoGrowth.apply
#check Library.Mini.Tracked.Disposed.expired

#check Library.Mini.Tracked.Create.failed
#check Library.Mini.Remove.use
#check Library.Search.Spec.call
#check Library.Search.Spec.framed

#check Library.Mini.Append.Spec.call
#check Library.Mini.Destructor.use
#check Library.Mini.PlanDestructor.use
#check Library.Search.Caller.verify
#check Library.Ring.Client.pushMany

#check Library.Mini.Growth.Constructor
#check Library.Mini.Transfer.Assignment
#check Library.Mini.Transfer.Constructor
#check Library.Ring.View.restore
#check Library.Ring.IteratorOps
#check Library.RefArray.Handles.exchange

#check Library.RefArray.Spec.exchange
#check Library.RefArray.Spec.access
#check Library.RefArray.Trace.run
#check Library.Ring.Iterators
#check Library.Mini.Grow.Completed.invalidates

#check Library.RefArray.Caller.verify
#check Library.Ring.Client.verifyHistory
#check Library.Ring.Client.callerWindow
#check Library.Mini.Grow.Spec
#check Library.Mini.Tracked.Transfer.Assignment
#check Library.Mini.Tracked.Transfer.Constructor

#check Framework.Automatic.Provider.clean
#check Framework.Automatic.Expression.gate
#check Framework.Automatic.Expression.literalInt
#check Framework.Automatic.WithInt.outer
#check Framework.Automatic.Class.Cursor.verify
#check Framework.Automatic.Class.Cursor.finish
#check Framework.Automatic.Class.Cursor.choose
#check Framework.Automatic.Run.inner
#check Framework.Automatic.Complete.verified

-- These rules must be usable before linking any application or test proof.
run_cmd do
  for mod in (← getEnv).header.moduleNames do
    if [`Theseus.Applications, `Theseus.Trial, `tests].any (·.isPrefixOf mod) then
      throwError "Application or test module {mod} visible to open clients"

#check Framework.JointLoop.Model.Laws.rule
#check Framework.Transport.method
#check Framework.Revalidate.Plan.Checked.reconstruct
#check Framework.Revalidate.Plan.Checked.invalidate
#check Framework.Pure.Linear.replay
#check Framework.Automatic.Inside.deref
#check Framework.Automatic.Inside.returning
#check Framework.Automatic.Run.innerExpression
#check Framework.Buffer.Scalar.Contract.reindex
#check Framework.Buffer.Scalar.Pack.premises
#check Framework.Buffer.Scalar.Pack.bounds
#check Framework.Buffer.Mutable.Contract.project
#check Framework.Buffer.Runs.discover
#check Framework.Buffer.Discovery.lexRank
#check Framework.Buffer.Discovery.Failure.retain
#check Framework.Buffer.Discovery.Failure.stable
