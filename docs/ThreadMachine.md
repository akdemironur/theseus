# Scoped mutexes and ordinary C++ instructions

[parallel.cpp](../examples/library/parallel.cpp) uses an automatic array,
two output integers and a single queue. The [runtime](../examples/library/parallel_runtime.cpp)
passes references to both workers, uses one nonrecursive mutex and joins
both before main reads the size. Construction, lock acquisition when
available, unlock and join must succeed. The supported wrappers return
normally. No thread moves a guard, acquires it recursively, retains a
borrow beyond join or runs an exception through a worker boundary.

[The scheduler](../Theseus/Library/Concurrent/Machine.lean) gives an
operational interpretation to this fragment. It also works with other
operation and result types. Compile the public declarations with
[the explicit import options](HeaderImport.md#client-calls-implemented-by-a-runtime).
The native runtime is a trusted implementation of the primitives. A
source correspondence proof must identify the worker definitions,
capture bindings, wrapper calls and lock scope as well as main. The
sequential interpreter alone has no semantics for those external calls.

* The initial block step enters main's scope. The scheduler holds the
  suspended continuation separately and runs the ordinary declaration
  code until its instruction stack is empty. Both output cells live in
  main throughout the worker interval.
* Main starts the left worker, starts the right, joins the left and joins
  the right. Workers may execute between these events. Starting activates
  the prebound references. A join needs an idle worker with no calls left.
* The worker's straight-line continuation stores its pending statements,
  the current wrapper arguments or saved answer, a sequence number and
  the last observed output. Invocation logs a call. Waiting for a busy
  guard has no enabled acquisition. The other worker may be running,
  and main can still take any enabled start or join.
* A successful acquisition enters the actual sequential code with a
  private operand stack. A single worker at a time has ordinary execution
  frames. Every ordinary step uses `Step p .all` and can be interrupted
  by another worker invoking or returning. A waiting or returning worker
  has no ordinary access. Pure argument passing of literals and reference
  identities and the empty guard's local bookkeeping are interpreted by
  scheduler control states. They consume no additional ordinary blocks.
* An empty instruction stack with a single result permits observation
  before the guard releases. A FIFO call reads the corresponding output
  cell in that very memory, checks that the return is a Boolean and
  records a commitment. Unlock transfers the store and saves the answer.
  Returning this saved value is separate, so returns may be reordered.
* After both joins, main resumes ordinary execution with the surviving
  store. [Path.sequential and Path.tail](../Theseus/Library/Concurrent/MachineRace.lean)
  prove equivalence to ordinary reachability on this suffix.
  `Tick.ordinary` and `Tick.owner_step` relate owner steps to the same
  sequential relation during a call.

The projected race log groups the ordinary setup and teardown intervals
into one event each. It conservatively considers every protected
instruction a conflicting access. [Path.raceFree](../Theseus/Library/Concurrent/MachineRace.lean)
applies to every finite path from boot, independently of functional
correctness. See [the ordering proof and controls](ConcurrentHistory.md).
Ordinary faults, malformed returns, blocking and global lack of progress
are distinct. The machine does not assume fairness, interpret arbitrary
native threads or model relaxed atomics.

[Resource accounting](../Theseus/Library/Concurrent/Protocol.lean)
reserves space for the full two scripts, including pending calls. The
[FIFO instance](../Theseus/Library/Concurrent/FifoModel.lean) allows two
block identifiers per call, twelve for setup and one for the size query,
all within the append-only machine limit. The [contract](../Theseus/Library/Concurrent/Contract.lean)
requires a proof over all instruction paths for each eligible operation.

## Concurrent proofs

Start with a `Source O A` and prove [Verified](../Theseus/Library/Concurrent/Contract.lean)
for a model with an abstract state and a `Resources` record. The two
input lists can have any finite length that fits the stated allocation
budget. Prove eligibility from the actual script elements.

1. Supply a setup path that allocates one heap, the protected state,
   both worker resources and a frame for main. [Invariant.allocate](../Theseus/Library/Concurrent/Invariant.lean)
   packages them with the empty history. Main's start transitions make
   the corresponding pending worker active. A worker can call only while
   active and idle.
2. Implement each operation using only the protected resources and that
   worker's local resources. [acquire](../Theseus/Library/Concurrent/Lock.lean)
   applies this rule once when the mutex is free. The other local and
   main's frame are separated by `Resources.split`. In the held state
   the heap authority describes the **return store**, sealed with a
   universal segment from the current ordinary configuration. No
   competing instruction can use that future store. The ghost authority
   prevents [duplicate invariant ownership](../Theseus/Library/Concurrent/Exclusive.lean).
3. Every intervening ordinary step shortens the segment proof.
   A competing invocation or reply preserves it. [Boundary](../Theseus/Library/Concurrent/Boundary.lean)
   rules out an early exit or fault. Only a matching result stack and
   memory observation discharge the guard. Release commits the abstract
   operation, reduces the allocation reserve and returns the updated
   local and protected resources to the invariant. Another worker may
   now take the lock before the first returns.
4. [Invariant.step](../Theseus/Library/Concurrent/Preservation.lean) covers
   every transition, including join. [Invariant.progress](../Theseus/Library/Concurrent/Progress.lean)
   gives an enabled transition in every pool state. Once both joins
   have completed, `Invariant.join` hands back all resources and the
   completed history to main's postcondition proof.

The [concurrent WP](../Theseus/Library/Concurrent/WP.lean) universally
quantifies over finite indices. Every successor layer requires the
current safety assertion and a guarded continuation for **each** enabled
step. [Verified.adequacy](../Theseus/Library/Concurrent/Adequacy.lean)
eliminates the Iris updates and laters along any given path. It gives
progress or a permitted normal result, together with race freedom.
`Verified.prefix` extracts the trace at a running state.
`Verified.joined` extracts completion, and `Verified.outcome` applies
the supplied result predicate. Reachable paths still need separate
witnesses. [The tests](../tests/ThreadWP.lean) include a witnessed
refutation of a wrong postcondition for the protected integer.
