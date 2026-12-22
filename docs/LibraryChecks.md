# Library verification checks and limits

The [audit](LogicAudit.md) checks Lean declarations and proof dependencies.
Sequential proofs cover every finite prefix under `Step p .all`.
Witnesses establish reachability. Native runs sample outcomes. Search
can exclude alternatives only when complete. The [opt-in tests](../fuzz/README.md)
measure differential checks and generated proofs separately.

## Starting point

At `1e6bdb6` the clean checkout used Lean 4.37.1, Iris-Lean `2875e0d`,
Cargo 1.100.1 and Ephyra 0.0.1. The target was C++20 on x86-64 Linux
LP64 with GCC 15.2.0 and Clang 22.1.2 at `-O0` and `-O2`. Clang resolves
names, overloads and templates. The kernel checks the resulting deep
embedding under the [translation assumptions](HeaderImport.md).

`lake build` and `scripts/check.sh` passed. The serial differential run
at seed 20261218 passed 145 tests with 80 ignored. All 45 generator macro
checks passed separately. The `member_layout` smoke test and replay
`20261218:0` passed. The reference proof batch at that seed checked six
sources. Replay `8731209:5` also passed. The
[earlier paired experiment](Ephyra.md#paired-measurements)
started at `47957c6`. Its postfix and counted-loop repairs predate this
baseline.

The [native probes](LibraryProbes.md) agreed across all configurations.
Reverse returned 42, the queue clients 0 and 20, and the upstream
clients 20 and 50. Reverse imported. The standalone queue header lacked
`main`. All four clients with headers stopped at the include filter.

## Checks by library

[Proof commands](../fuzz/README.md#manual-proof-campaign) list the
prerequisites and boundary switches. Draw indices start at zero.

### 1. Slices and the borrowed FIFO

[Reverse](ReverseSteps.md) preserves the neighbors of a subrange. The
[two queue clients](../Theseus/Library/Queue/Results.lean) reach 0 and 20.
The second witness refutes 30. Generated proofs used 386059 for `reverse`
and 386167 for `queue`. The baseline reverse searches reached 42 but
exhausted both 500,000 and ten million nodes.
The [synthetic identity prediction](../fuzz/README.md#reversing-borrowed-slices)
shrank from five cells to `[0, -1]`. Correct observers returned 0 on
both inputs. The deliberately wrong observers returned 3 and 1.

An underspecified `fresh_array` application exhausted elaboration
heartbeats in [Slice](../tests/Slice.lean). Naming the two memories,
block and values resolved it. Plain `rfl` did not unfold the reverse
execution. Its [witness](../Theseus/Library/Reverse/Witness.lean)
uses kernel reduction with fuel 400. That fuel bounds only the witness.

### 2. Allocation, unique ownership and lists

[Dynamic storage](DynamicStorage.md) covers reversal returning 30 and
initializer rollback catching 17. The [owner checks](../tests/unique.py)
match allocation identities and reject deleted copies. The
[list result](../Theseus/Library/IntList/Results.lean) refutes both
returning the old head and accepting an aliased pop output. Generated
proof seeds were 386179 for `dynamic`, 623135 for `unique` and
623146 for `list`.
See [D70](../DISAGREEMENTS.md#d70--a-checksum-could-hide-a-missing-destructor)
for the earlier checksum collision motivating exact event checks.

The two-list caller `623146:1` cleared twice, reused the list and reversed
twice. Setting the initializer and delta to zero still exhausted ten
million nodes. At `--nodes 100000000 --fuel 2000` the original and reduced
sources completed with 115 and 0. The driver requires completion at this
larger limit. See [the list search limits](Ephyra.md#list-search-limits).

### 3. Controlled growth and rollback

[MiniVector](MiniVector.md) has contiguous pointer slots and separately
allocated elements. It assumes successful allocation after each explicit
charge and nonthrowing destruction. The [rollback client](MiniCaller.md)
returns 42 and the [history client](../Theseus/Library/Mini/HistoryResults.lean)
returns 19. [Failure-index checks](../tests/MiniFailureIndex.lean)
reject an off-by-one table charge and a wrong exception code. The
exact counter sum must fit in a signed int. Generated
`mini` replay `883252:0` and `history` replay `20270214:0` passed.

[D71](../DISAGREEMENTS.md#d71--assigning-through-named-object-pointers)
documents the rejection of the first fixed `tracked_moves` input at
`523f5a6` before draw zero. One named pointer,
a live object and self-assignment retained the diagnostic
`move assignment requires fixed objects and a direct xvalue cast`.
After `ddd4d9d` the original and minimum completed with 0. The fixed
inputs, replay `623231:0` and fresh seed 623233 passed. The
[operand controls](../tests/header_import.py) isolate the assignment
so a surrounding comparison cannot trigger a different restriction.

Importing both move rule modules exposed a duplicate `Transfer.start`.
The constructor lemma became `startCtor` and [MiniTransfers](../tests/MiniTransfers.lean)
checks the two contracts together. Reducing a concrete `Growth.result`
also exhausted 200,000 heartbeats. [`seed_of`](../Theseus/Library/Mini/RelocateFrontier.lean)
abstracts the intermediate state without raising the limit. A separate
source match failed at `mini_vector.hpp:133:7`. The [expected syntax](../Theseus/Library/Mini/RelocateSyntax.lean)
needed the full-expression cleanup around the placeholder assignment.

Two [dependency checks](../tests/LogicDependencies.lean) initially
targeted the wrong declarations. Vector reads use `Backing.at_result`
and `Inside.loadData`. The wrong-plan proof has its own root,
`Push.mismatch`. Both checks now follow the actual proofs.

### 4. Template selections and iterators

[Generic proofs](Generic.md) cover reference arrays of `int` and
`Tracked`, and raw and class searches on `int` and `unsigned`, each
at capacities two and four. Exchanging handles leaves pointee ownership
with the caller. Clang checks const qualification. Lean checks the
selected bodies, read-only traversal and preservation of framed cells.
[Import controls](../tests/search_import.py) independently change
the element type and capacity. [Reallocation](../Theseus/Library/Search/Lifetime.lean)
rejects mixing the old start with a new end and invalidates all old
positions on deletion.

Replay `refarray` at `883235:1` and `search` at `997497:1`. Fresh seeds
883236 and 997499 passed. The paired `pointer_search`, `cursor_search`
and `cursor_trace` checks at 997500 covered duplicate values, hits,
misses and empty subranges with complete comparisons.

### 5. The upstream ring

The [import driver](../tests/ring_import.py) verifies the v0.7.0 header
and license digests. The unchanged isolated copy passes. Adding a comment
breaks freshness, disabling assertions breaks configuration matching
and changing `CapacityIsPowerOf2` selects an absent specialization.
[Window and weighted](Ring.md) use the same default implementation and
reach only 20 and 50. Both exhausted ten million nodes in ordinary
depth-first searches. Coalescing equal pending states at the same depth
completed both within 500,000 nodes.

At seed 20270222 `ring_traces` completed all nine coalesced comparisons
with two ordinary depth-first cutoffs. Both generated `ring` clients
passed. The [capacity-one control](../fuzz/tests/differential/ring.rs)
expects 11 to survive inserting 22 and returns 1. The
[mixed push test](../tests/RingMixedSources.lean) checks equal values across
both overloads and rejects loans from the receiver or its backing array.

### 6. Protected operations

The [protected cell](ProtectedCell.md) reaches 2. The [FIFO](ConcurrentFIFO.md)
reaches 0 and 1. These proofs assume successful synchronization in the
scoped two-worker fragment and make no fairness claim. Inlining the
unsupported out-of-line guard exposed
`no definition of 'lock_mutex'`. The [link test](../tests/parallel_import.py)
checks six explicit external declarations. The harness now expects
status 1 and stderr for this failed import, 2 and stdout for execution
with `--link`.

The [concurrent checks](../fuzz/Concurrent.md) separate generated scripts
over the hand translation from proofs importing fresh clients. With
`THESEUS_FIFO` set, the small exhaustive comparison checked 48 cases.
The Lean runner and the Rust scheduler agreed on 396 complete histories.
The Rust scheduler and the independent checker also compared 1,092
visible prefixes. Replay `20270216:0` and fresh seed
20270218 passed. The synthetic `fifo_overlap_reduction` shrinks the false
claim that the first invocation wins to two overlapping pushes at
capacity one. [Changing only the failed pop output](../Theseus/Library/Concurrent/FifoWitnessControl.lean)
also rules out every legal sequential explanation.

## Focused replays

After the [documented build](../fuzz/README.md#manual-proof-campaign),
run from the repository root. Keep the original regression directory
separate and use the generator version matching the input.

```sh
set -e
work=$(mktemp -d)
cp .lake/build/bin/theseus "$work/theseus"
export THESEUS="$work/theseus" THESEUS_FIFO="$PWD/fuzz/fifo-runner"
export LEAN_NUM_THREADS=1
EPHYRA_REGRESSIONS_DIR=$(mktemp -d) EPHYRA_REPLAY=20270219:10 EPHYRA_TESTS=0 \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential mini_growth -- --exact --nocapture
EPHYRA_REPLAY=623146:1 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py list --jobs 1
EPHYRA_SEED=20270220 EPHYRA_TESTS=2 python3 fuzz/proof_campaign.py history --jobs 1
EPHYRA_REGRESSIONS_DIR=$(mktemp -d) EPHYRA_REPLAY=20270216:0 EPHYRA_TESTS=0 \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent fifo_histories -- --exact --nocapture
```

Check the test name and replay point alongside process status. The
filter `placement_int` matched nothing. Use `scalar_replacement`.
