# A shared bounded FIFO

[parallel.cpp](../examples/library/parallel.cpp) imports the same
[queue.hpp](../examples/library/queue.hpp) as the sequential clients.
Both workers can produce and consume. A successful push at capacity
one requires an empty queue. A failed pop leaves its caller's output
unchanged, even if the other worker has just popped a different value.
The result of main is the size after both joins.

## Reuse the proof

* [Entry](../Theseus/Library/Concurrent/FifoEntry.lean) checks the
  straight-line workers, launch and join statements, guard, wrappers
  and source bindings. [Extraction](../Theseus/Library/Concurrent/FifoExtract.lean)
  reads commands and values from the imported bodies. Two valid entries
  for the same program necessarily agree on both command lists.
* Supply a [Queue.CertifiedSpec](../Theseus/Library/Queue/Contract.lean).
  The same certified operations supply the sequential specification.
  [Method.segment](../Theseus/Logic/CertifiedMethod.lean) exposes their
  all-orders instruction paths without opening the representation.
  [FIFO.method](../Theseus/Library/Concurrent/FifoMethod.lean) pairs
  the concrete returned Boolean with an actual read of the output cell
  in that store. The other output and main's frame remain separate.
* Apply [FIFO.verify](../Theseus/Library/Concurrent/FifoClient.lean)
  with a valid layout, signed 32-bit operands and a budget of
  `12 + 2 * (left.length + right.length) + 1 ≤ 2^31`. The capacity
  is positive and at most `2^30`. Either script may be empty.
  The worker template uses integer literals and each worker's own
  reference. Use the [generated clients](../fuzz/proof_fifo.py) for
  examples of changing scripts, capacities and schedules.
* The [hand link](../Theseus/Library/Concurrent/FifoLink.lean) and
  [implementation](../Theseus/Library/Queue/Implementation.lean)
  discharge those obligations for the imported program. See
  [FIFO.verified](../Theseus/Library/Concurrent/FifoVerified.lean).

## What follows for every finite execution

[Safety](ThreadMachine.md) includes enabled progress, absence of
ordinary faults, race freedom and a normal size result on completion.
A busy mutex blocks the contender. There is no claim of fairness or
of a bound on scheduling delay. The proof assumes the successful
external primitives of the scoped two-worker fragment. It excludes
exceptions from wrappers, general native threads and relaxed atomics.

[Refinement](../Theseus/Library/Concurrent/FifoRefinement.lean)
places a commitment at release, after every protected instruction
and before reply. This applies equally to full and empty failures.
A prefix can retain committed calls awaiting reply and omit calls
still awaiting commitment. `Refines.visible` erases the markers.
The [history proofs](ConcurrentHistory.md) give invocation matching,
thread order, real-time precedence and a sequential explanation.
The same placed explanation has a capacity bound and a FIFO delivery
trace with producer identities, including for equal values.

`FIFO.finished` equates the recorded invocations to the extracted
scripts and requires every call to have a reply. [Verified.recover](../Theseus/Library/Concurrent/Recovery.lean)
recovers main's resources at the start of the actual sequential suffix.
[FIFO.teardown](../Theseus/Library/Concurrent/FifoCleanup.lean)
factors the suffix through a live state where every block is gone
and only the empty outer scope remains. The return value agrees with
the remaining logical items. `FIFO.clean` specializes this to main.

The [witnesses](../Theseus/Library/Concurrent/FifoWitness.lean)
start with overlapping calls. Taking the first worker's lock first
can leave one item. Running the second worker's operations first
can instead fill the queue, make the first push fail and leave zero.
A third execution delays a successful push reply until another worker
has removed that item. [The result theorem](../Theseus/Library/Concurrent/FifoResults.lean)
excludes every other outcome. [Changing just the failed pop's output](../Theseus/Library/Concurrent/FifoWitnessControl.lean)
makes **every** legal explanation impossible.

## Reproduce

```sh
lake build Theseus.Library.Concurrent.FifoResults Theseus.Library.Concurrent.FifoWitnessControl
python3 tests/parallel_import.py
lake env lean tests/ConcurrentFIFO.lean
lake env lean tests/ConcurrentRuns.lean
```

For bounded comparisons and proof generation, use the
[opt-in checks](../fuzz/Concurrent.md). These measurements are
independent of the universal proof.
