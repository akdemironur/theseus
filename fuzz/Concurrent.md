# Concurrent FIFO properties

The `concurrent` integration test measures histories separately from
sequential instruction counts. Run it from the repository root. Set
`THESEUS_FIFO` to the absolute path of the matching executable scheduler
to check the machine. An unset variable runs just the Rust scheduler,
independent checker and native observations, with an explicit notice.

```sh
lake build Theseus.Library.Concurrent.FifoRun
export THESEUS_FIFO="$PWD/fuzz/fifo-runner"
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent __ephyra_check -- --ignored --nocapture
EPHYRA_SEED=20270124 EPHYRA_TESTS=4 cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent -- --test-threads=1 --nocapture
EPHYRA_REPLAY=20270124:0 EPHYRA_TESTS=0 cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent fifo_histories -- --exact --nocapture
```

## Domain and expectation

The [generator](tests/concurrent.rs) chooses capacity 1 through 3, two
nonempty scripts with up to three operations each and a sequence of
thread preferences. A digit 1, 2 or 3 pushes that value. Zero pops into
the worker's own integer, initialized to 123. The final observation is
size after both joins. Every Boolean and every resulting output cell,
including an unchanged output after empty pop, must match a legal FIFO
explanation.

Each operation has four scheduling choices, at invocation, acquisition,
release and reply. The ordinary protected body runs through release.
If the preferred worker is blocked or done, the other worker advances.
The first two generated choices issue one invocation from each worker.
Remaining preferences are truncated or padded with zeros to match the
scripts. Shrinking either script or the preferences regenerates every
dependent observation while retaining an overlap. The synthetic
`fifo_overlap_reduction` control shrinks a counterexample to the claim
that the first invocation wins. At capacity one it preserves two
overlapping pushes with the later invocation returning success first.

The [checker](tests/concurrent/oracle.rs) parses invocations in each
worker's program order and retains each return time and answer. It
searches all eligible next invocations. Earlier calls by the same
worker and calls that already returned before this one began must come
first. Each step uses an ordinary list. Pending calls can be completed
with the resulting FIFO answer or dropped if no further operation needs
them. The [Rust scheduler](tests/concurrent/model.rs) uses a fixed array
and circular indices, checking that each scheduled prefix admits its
actual queue contents. The checker never sees lock actions or operation
points. Controls cover changed output, real-time inversions, wrong FIFO
order, stale final size, malformed events and pending calls.

For one invocation per worker, `fifo_exhaustive` covers all 48 combinations
of scripts and capacity, including schedules without overlap. For each,
it compares all 256 preference strings against the checker on all six
visible event orders, candidate answers and sizes. It compares the
complete sets of histories and the sets of visible prefixes. This finite
comparison is separate from the arbitrary-prefix Lean theorems.

## Native eligibility

The [renderer](tests/concurrent/native.rs) uses the unchanged
[IntQueue header](../examples/library/queue.hpp). The queue, initialized
array and mutex are created before either worker and outlive both joins.
Distinct worker stack cells never alias one another or the buffer.
Capacity, head, count and all additions are small nonnegative integers,
the divisor is positive, and at most twelve stamps are issued. Each
worker takes a scoped nonrecursive mutex around every queue operation.
Its guard releases on return. The main thread reads queue metadata and
stamps only after both joins. This uses successful construction, lock and
join under [thread.thread.constr paragraph 7](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.constr#7),
[thread.mutex.requirements.mutex paragraphs 5–11](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.requirements.mutex#5)
and [thread.thread.member paragraph 4](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.member#4).

The native-only recorder reserves a fresh array element with each
sequentially consistent atomic increment. Distinct non-overlapping
records are written once, outside the lock, and read after join.
Invocation and response markers surround each wrapper. See
[atomics.order paragraph 4](https://timsong-cpp.github.io/cppwp/n4861/atomics.order#4).
Each eligible program runs under GCC and Clang with `-std=c++20 -pthread`
and both `-O0` and `-O2`. Every resulting history must belong to the
permitted set. No particular ordering is required. A compile failure,
timeout, signal, nonzero exit or invalid transcript fails the check.

## Scheduler interface

[The bridge](tests/concurrent/machine.rs) passes four arguments, capacity,
worker zero script, worker one script and either the preference digits or
`all`. A deterministic run emits one newline-terminated history, for
example `c0 c1 r1:0:123 r0:1:123 s:1`. Each response gives worker number,
success bit and output after the operation. Even an empty final queue
emits `s:0`. The generated schedule must match the reference history and
pass the independent checker. For the one-call scripts, `all` must emit
`complete` followed by exactly the set of full histories, one per line.
Incomplete explorations, duplicate lines, extra diagnostics and missing
histories are rejected.

## What the runner checks

[`fifo-runner`](fifo-runner) invokes [the Lean driver](FifoRunner.lean)
through `lake env lean -j1 --run`. Building the imported modules once keeps
this opt-in path independent of the production CLI. The runner uses
[the concurrent machine](../Theseus/Library/Concurrent/Machine.lean)
with a generated capacity and worker scripts. It executes setup, the
actual [imported queue methods](../examples/library/queue.hpp), the
post-join size query and teardown. Each script instantiates
`FIFO.source` directly. The Rust scheduling comparison reuses the hand
translation. The separate [generated proof campaign](README.md#manual-proof-campaign)
imports each fresh C++ translation unit, proves its source match and
uses that exact program for kernel-checked scheduler paths.

[Scheduler.next_iff](../Theseus/Library/Concurrent/Scheduler.lean)
checks both ordinary successor lists. A digit schedule chooses the
fixed interpreter. With `all` the scheduler tries each runnable worker
at the four intervention points and explores all ordinary argument
and expression orders inside each segment. Both modes allow 1,024
steps per segment, including the release check for a protected call.
A cutoff, missing observation, inconsistent output cell or uncompleted
worker fails the run. Only complete runs contribute visible histories.
The enumeration checks the small scheduler domain. The concurrent
adequacy and linearizability proofs cover arbitrary finite prefixes.

For the actual [parallel.cpp](../examples/library/parallel.cpp),
[three witnesses](../Theseus/Library/Concurrent/FifoWitness.lean)
use the full source match to start at the imported `initial` state.
Two overlapping schedules visit both lock orders and reach different
normal results, 0 and 1. In a third schedule, the consumer reads 10
and returns before the producer replies. The
[changed-output control](../Theseus/Library/Concurrent/FifoWitnessControl.lean)
replaces 123 by 10 on a failed pop and excludes every sequential
explanation of that public history.

```sh
lake build Theseus.Library.Concurrent.FifoWitnessControl
lake env lean tests/ConcurrentRuns.lean
```

## Proof generation notes

During development, `fifo` at seed 20270131 exposed a memory cost in the
experimental path proof. Matching an empty candidate list with
`contradiction` forced Lean to inspect an unreduced scheduler equation.
For a two-command client the general path proof reproduced
`INTERNAL PANIC: out of memory` before evaluating a specific schedule
under a 10 GiB address-space cap.
Eliminating just the impossible list equality worked at the same cap.
The generator now extracts a singleton fixed result and checks its
entire machine log and exit by kernel reduction. The corresponding
six-command proof used under 1.6 GiB resident memory in a local run.

The same 10 GiB virtual limit intermittently produced
`failed to create thread: Resource temporarily unavailable` at driver
startup. The script selects one Lean thread. Replays and boundary checks
passed with `LEAN_NUM_THREADS=1` and a 12 GiB virtual limit. These are
local diagnostic settings. A failed process or incomplete enumeration
always invalidates the run.

The first self-check after shortening both worker scripts rejected
`Case(family='fifo', shape=3, n=3, k=2)`. The older check required the
first field to be constant. Here it encodes the entire left script.
The FIFO check now requires strict decrease in the sum of both script
codes and capacity, with both initial operation kinds unchanged. Other
families retain their original checks.
