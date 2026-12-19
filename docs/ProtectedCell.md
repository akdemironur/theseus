# A protected integer shared by two workers

[cell.cpp](../examples/library/cell.cpp) initializes an integer to zero.
Each worker acquires the same mutex, calls
[bump](../examples/library/cell.hpp) once and releases the mutex when
its guard goes out of scope. Main starts both workers, joins both and
returns the integer. **The only reachable outcome is 2.** The worker
that acquires the mutex first observes 1. The other observes 2. The
workers discard their individual results. The concurrent machine
retains them in the operation history.

## Where the C++ enters the proof

[CellLibrary](../Theseus/Library/Concurrent/CellLibrary.lean) imports
the header separately from the [client](../Theseus/Library/Concurrent/CellProgram.lean).
[Cell.Entry](../Theseus/Library/Concurrent/CellSyntax.lean) checks the
client's main declaration and initial state, the worker body, shared
reference argument, start and join order, declaration uniqueness and
the [guard](../Theseus/Library/Concurrent/Guard.lean). Its constructor
and destructor must call the two distinct mutex primitives. The
header relation checks the definition of `bump` in the client, including
the comparison with the profile's signed integer maximum.

The [native runtime](../examples/library/cell_runtime.cpp) implements
the six primitives with two threads and one mutex. Its agreement with
the primitive contracts is an assumption. The import records the
external calls and leaves their definitions outside the translated
program. This fragment assumes successful thread creation, mutex
operations and joins. Workers have no exceptional exits. The time at
which a waiting worker acquires the mutex is unspecified. No fairness
or termination guarantee for the native threads is needed.

The [machine](ThreadMachine.md) tracks both
program counters. It represents the empty guard's lifetime by mutex
ownership. On acquisition, `Cell.enter` looks up the captured reference
in main's scope and binds the worker's reference parameter. `Cell.launch`
checks that both start calls borrow the same named object. It remains
live and stationary until both joins. The actual call expression
and the two enclosing scope exits are ordinary instructions. At release
the machine records the result. A reply can occur later, after the
other worker commits. This distinction matters even though neither
worker saves a result in user memory.

## Reuse the increment and client proofs

The [header proof](../Theseus/Library/Concurrent/CellBody.lean) covers
an arbitrary live canonical `int` and any ordinary caller continuation.
The branch rule handles every admitted order of the comparison
operands. The increment is evaluated only below 2147483647. At the
limit, the old value is returned unchanged.

The [shared resource](../Theseus/Library/Concurrent/CellMethod.lean)
contains the current scalar permission. `Cell.exclusive` excludes a
second simultaneous owner. The allocation ticket remains with main.
The combined [caller](../Theseus/Library/Concurrent/CellClient.lean)
needs the ordinary call specification, an exact entry match and a
representable initial value.
The generic proof can be used without importing either concrete source.

```lean
import Theseus.Library.Concurrent.CellClient
open Theseus Theseus.Library.Concurrent

example {p : Program} {loc : Guard.Loc} {n : Int}
    (entry : Cell.Entry p loc n) (ok : Logic.Fits n) (spec : Cell.Spec p) :
    Verified p (Cell.source loc n) (Cell.model n) Cell.resources (Cell.post n) :=
  Cell.verify entry ok spec
```

For each history prefix, [Cell.count](../Theseus/Library/Concurrent/CellRules.lean)
says that advancing the shared
value once per outstanding increment gives the original value advanced
twice. A pending worker owes one increment until it commits. Acquiring
the lock or delaying the reply does not change this count. After both
joins, `Cell.joined` gives the final value. `Cell.cleanup` consumes the
cell permission together with main's allocation ticket and proves an
empty store in the live state before main returns.

The concrete [link](../Theseus/Library/Concurrent/CellLink.lean)
instantiates both proofs. Changing the initial literal invalidates
the entry match. A postcondition of exactly two more than the input
would be false for 2147483646 and 2147483647. The general postcondition
uses two saturating increments.

## From the open proof to an exact outcome

[Concurrent adequacy](../Theseus/Library/Concurrent/Adequacy.lean)
applies to every finite machine path starting at the imported entry.
[Cell.safety](../Theseus/Library/Concurrent/CellSafety.lean) gives
progress together with the absence of a race on the ordinary accesses.
A worker may be blocked while the other holds the mutex. At every
running prefix, some transition remains enabled. `Cell.Witness.blocked`
exhibits an actual wait for either choice of owner and gives an
ordinary instruction the owner can execute. `Cell.progress`
also proves that the committed values form a prefix of `[1,2]`.
`Cell.afterJoins` gives equality, including at intermediate states
of main's return. [Cell.exactResult](../Theseus/Library/Concurrent/CellResults.lean)
combines this client's safety and independent reachability. The
following negative control rules out a postcondition allowing only
one increment, for **any** proposed resource invariant.

```lean
import Theseus.Library.Concurrent.CellResults
open Theseus Theseus.Library.Concurrent

example (r : Resources Int) :
    ¬ Verified Cell.program Cell.config (Cell.model 0) r (fun _ result => result = 1) :=
  Cell.reject_lost r
```

## Check the result

From the repository root with the [project dependencies](../README.md)
and POSIX thread support, run

```sh
lake build theseus Theseus.Library.Concurrent.CellResults
python3 tests/cell_import.py
lake env lean tests/CellRun.lean
```

The [import test](../tests/cell_import.py) checks both saved translations
and a fresh import. It verifies rejection of a changed increment and
of a guard that releases the mutex too soon. Only the intact worker
body is used in native runs. GCC and Clang at both `-O0` and `-O2` check
the return values 2 and 255 from initial values 0 and 253.

The [witnesses](../Theseus/Library/Concurrent/CellWitness.lean) prove
reachability of two overlapping histories by kernel reduction. Both
invocations occur before either release. Either worker can commit
first. The [bounded regression](../tests/CellRun.lean) explores eight
scheduler grants, with 64 ordinary steps available for each segment.
It branches on every runnable worker at invocation, acquisition,
execution through release and reply, and on ordinary operand orders.
For that schedule family it checks all 20 possible orders of the
workers' two triples of visible events. The checker verifies each
commit and delayed response and rejects a duplicated invocation or a
wrong value. The proof for arbitrary prefixes also covers interventions
within a critical section.
