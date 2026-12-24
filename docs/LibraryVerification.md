# Verifying C++20 libraries in Theseus

Start with the [fresh header tutorial](LogicTutorial.md). The
[public logic](Logic.md) explains what the assertions mean. See
[the exact types](LogicSignatures.md) for the Lean declarations in
[the axiom audit](../tests/Audit.lean). Search by the qualified name,
such as `Theseus.Library.Queue.implementation`.

## Reading the results

The import and proof links below point to Lean modules. Each row goes
from C++ to imported terms, then from a public contract to a body proof
and from an independent caller to the link. The witness and result links
give execution witnesses and the exact result. Values in parentheses
are normal return values in source order.

For sequential clients the [WP and adequacy theorem](../Theseus/Logic/WP.lean)
start at `initial p` and cover every reachable finite prefix under
`Step p .all`. A live prefix admits progress. Closed ordinary and
caught-exception clients exclude faults and unexpected termination.
The [normal-result rule](../Theseus/Logic/Normal.lean) packages these
conclusions for integer returns. The independent witnesses establish
that the stated results are reachable. Neither reduction of a witness
nor a bounded set comparison proves safety. See phase 6 for
the analogous result over concurrent paths.

| Library and outcome | Sources and imports | Contract and implementation | Caller and link | Witness and result | Selected checks |
| --- | --- | --- | --- | --- | --- |
| Header tutorial (42, 72) | [award.hpp](../examples/library/award.hpp), [points.cpp](../examples/library/points.cpp), [points_more.cpp](../examples/library/points_more.cpp) → [Library](../Theseus/Library/Tutorial/Library.lean), [Program](../Theseus/Library/Tutorial/Program.lean), [More](../Theseus/Library/Tutorial/More.lean) | [Contract](../Theseus/Library/Tutorial/Contract.lean) → [Body](../Theseus/Library/Tutorial/Body.lean) | [Client](../Theseus/Library/Tutorial/Client.lean) → [Link](../Theseus/Library/Tutorial/Link.lean) | [Witness](../Theseus/Library/Tutorial/Witness.lean), [Results](../Theseus/Library/Tutorial/Results.lean) | [LogicClients.lean](../tests/LogicClients.lean) |
| 1 · Reverse twice (42) | [reverse.cpp](../examples/library/reverse.cpp) → [Program](../Theseus/Library/Reverse/Program.lean) | [Contract](../Theseus/Library/Reverse/Contract.lean) → [Body](../Theseus/Library/Reverse/Body.lean) | [Client](../Theseus/Library/Reverse/Client.lean) → [Link](../Theseus/Library/Reverse/Link.lean) | [Witness](../Theseus/Library/Reverse/Witness.lean), [Results](../Theseus/Library/Reverse/Results.lean) | [ReverseInvariant.lean](../tests/ReverseInvariant.lean), [ReverseLink.lean](../tests/ReverseLink.lean) |
| 1 · Bounded FIFO (0, 20) | [queue.hpp](../examples/library/queue.hpp), [queue_a.cpp](../examples/library/queue_a.cpp), [queue_b.cpp](../examples/library/queue_b.cpp) → [Library](../Theseus/Library/Queue/Library.lean), [A](../Theseus/Library/Queue/A.lean), [B](../Theseus/Library/Queue/B.lean) | [Contract](../Theseus/Library/Queue/Contract.lean) → [Implementation](../Theseus/Library/Queue/Implementation.lean) | [ClientA](../Theseus/Library/Queue/ClientA.lean), [ClientB](../Theseus/Library/Queue/ClientB.lean) → [Links](../Theseus/Library/Queue/Links.lean), [Link](../Theseus/Library/Queue/Link.lean) | [Witness](../Theseus/Library/Queue/Witness.lean), [Results](../Theseus/Library/Queue/Results.lean) | [queue_import.py](../tests/queue_import.py), [QueuePair.lean](../tests/QueuePair.lean) |
| 2 · Dynamic reversal (30) | [reverse.hpp](../examples/library/reverse.hpp), [dynamic_reverse.cpp](../examples/library/dynamic_reverse.cpp) → [Library](../Theseus/Library/Dynamic/Library.lean), [Program](../Theseus/Library/Dynamic/Program.lean) | [Rules](../Theseus/Library/Dynamic/Rules.lean) → [Source](../Theseus/Library/Dynamic/Source.lean), [reverse_spec](../Theseus/Library/Dynamic/Link.lean) | [Client](../Theseus/Library/Dynamic/Client.lean) → [Link](../Theseus/Library/Dynamic/Link.lean) | [Witness](../Theseus/Library/Dynamic/Witness.lean), [Results](../Theseus/Library/Dynamic/Results.lean) | [dynamic.py](../tests/dynamic.py), [DynamicLink.lean](../tests/DynamicLink.lean) |
| 2 · Array rollback (17) | [array_rollback.cpp](../examples/library/array_rollback.cpp) → [RollbackProgram](../Theseus/Library/Dynamic/RollbackProgram.lean) | [Raises](../Theseus/Library/Dynamic/Rollback.lean) → [rule](../Theseus/Library/Dynamic/Rollback.lean) | [Handler](../Theseus/Library/Dynamic/Handler.lean) → [RollbackLink](../Theseus/Library/Dynamic/RollbackLink.lean) | [RollbackWitness](../Theseus/Library/Dynamic/RollbackWitness.lean), [RollbackResults](../Theseus/Library/Dynamic/RollbackResults.lean) | [DynamicRollback.lean](../tests/DynamicRollback.lean) |
| 2 · Move-only owner (42, 20) | [unique_int.hpp](../examples/library/unique_int.hpp), [unique_a.cpp](../examples/library/unique_a.cpp), [unique_b.cpp](../examples/library/unique_b.cpp) → [Library](../Theseus/Library/Unique/Library.lean), [ProgramA](../Theseus/Library/Unique/ProgramA.lean), [ProgramB](../Theseus/Library/Unique/ProgramB.lean) | [Spec](../Theseus/Library/Unique/Spec.lean) → [Implementation](../Theseus/Library/Unique/Implementation.lean) | [Client](../Theseus/Library/Unique/Client.lean) → [Links](../Theseus/Library/Unique/Links.lean), [Link](../Theseus/Library/Unique/Link.lean) | [Witness](../Theseus/Library/Unique/Witness.lean), [Results](../Theseus/Library/Unique/Results.lean) | [unique.py](../tests/unique.py), [UniqueLink.lean](../tests/UniqueLink.lean) |
| 2 · Two lists (42) | [int_list.hpp](../examples/library/int_list.hpp), [list.cpp](../examples/library/list.cpp) → [Library](../Theseus/Library/IntList/Library.lean), [Program](../Theseus/Library/IntList/Program.lean) | [Contract](../Theseus/Library/IntList/Contract.lean) → [Implementation](../Theseus/Library/IntList/Implementation.lean) | [Client](../Theseus/Library/IntList/Client.lean) → [Links](../Theseus/Library/IntList/Links.lean), [Link](../Theseus/Library/IntList/Link.lean) | [Witness](../Theseus/Library/IntList/Witness.lean), [Results](../Theseus/Library/IntList/Results.lean) | [list_import.py](../tests/list_import.py), [ListLink.lean](../tests/ListLink.lean) |
| 3 · Vector rollback (42) | [mini_vector.hpp](../examples/library/mini_vector.hpp), [vector.cpp](../examples/library/vector.cpp) → [Library](../Theseus/Library/Mini/Library.lean), [Program](../Theseus/Library/Mini/Program.lean) | [ClientFrame](../Theseus/Library/Mini/ClientFrame.lean) → [Implementation](../Theseus/Library/Mini/Implementation.lean) | [Client](../Theseus/Library/Mini/Client.lean) → [Links](../Theseus/Library/Mini/Links.lean), [ClientLink](../Theseus/Library/Mini/ClientLink.lean) | [Witness](../Theseus/Library/Mini/Witness.lean), [Results](../Theseus/Library/Mini/Results.lean) | [mini_import.py](../tests/mini_import.py), [MiniFailureIndex.lean](../tests/MiniFailureIndex.lean) |
| 3 · Vector growth (19) | [mini_vector.hpp](../examples/library/mini_vector.hpp), [history.cpp](../examples/library/history.cpp) → [Library](../Theseus/Library/Mini/Library.lean), [HistoryProgram](../Theseus/Library/Mini/HistoryProgram.lean) | [HistoryAPI](../Theseus/Library/Mini/HistoryAPI.lean) → [HistoryLink](../Theseus/Library/Mini/HistoryLink.lean) | [HistoryClient](../Theseus/Library/Mini/HistoryClient.lean) → [HistoryClientLink](../Theseus/Library/Mini/HistoryClientLink.lean) | [HistoryWitness](../Theseus/Library/Mini/HistoryWitness.lean), [HistoryResults](../Theseus/Library/Mini/HistoryResults.lean) | [MiniHistoryUse.lean](../tests/MiniHistoryUse.lean), [MiniExchangeUse.lean](../tests/MiniExchangeUse.lean) |
| 4 · Reference arrays (42, 20) | [ref_array.hpp](../examples/library/ref_array.hpp), [ref_a.cpp](../examples/library/ref_a.cpp), [ref_b.cpp](../examples/library/ref_b.cpp) → [Library](../Theseus/Library/RefArray/Library.lean), [Numbers](../Theseus/Library/RefArray/Numbers.lean), [Objects](../Theseus/Library/RefArray/Objects.lean) | [Contract](../Theseus/Library/RefArray/Contract.lean) → [Implementation](../Theseus/Library/RefArray/Implementation.lean) | [Client](../Theseus/Library/RefArray/Client.lean) → [NumberLink](../Theseus/Library/RefArray/NumberLink.lean), [ObjectLink](../Theseus/Library/RefArray/ObjectLink.lean) | [Witness](../Theseus/Library/RefArray/Witness.lean), [Results](../Theseus/Library/RefArray/Results.lean) | [ref_array_import.py](../tests/ref_array_import.py) |
| 4 · First match (1, 2) | [search.hpp](../examples/library/search.hpp), [search_pointer.cpp](../examples/library/search_pointer.cpp), [search_cursor.cpp](../examples/library/search_cursor.cpp) → [Library](../Theseus/Library/Search/Library.lean), [Pointer](../Theseus/Library/Search/Pointer.lean), [Cursor](../Theseus/Library/Search/Cursor.lean) | [Contract](../Theseus/Library/Search/Contract.lean) → [Implementation](../Theseus/Library/Search/Implementation.lean) | [Client](../Theseus/Library/Search/Client.lean) → [Links](../Theseus/Library/Search/Links.lean), [Link](../Theseus/Library/Search/Link.lean) | [Witness](../Theseus/Library/Search/Witness.lean), [Results](../Theseus/Library/Search/Results.lean) | [search_import.py](../tests/search_import.py) |
| 5 · Upstream ring (20, 50) | [ring_selection.cpp](../examples/library/ring_selection.cpp), [window.cpp](../examples/library/window.cpp), [weighted.cpp](../examples/library/weighted.cpp) → [Library](../Theseus/Library/Ring/Library.lean), [Window](../Theseus/Library/Ring/Window.lean), [Weighted](../Theseus/Library/Ring/Weighted.lean) | [API](../Theseus/Library/Ring/API.lean) → [Implementation](../Theseus/Library/Ring/Implementation.lean) | [Client](../Theseus/Library/Ring/Client.lean) → [WindowVerified](../Theseus/Library/Ring/WindowVerified.lean), [WeightedVerified](../Theseus/Library/Ring/WeightedVerified.lean) | [Witness](../Theseus/Library/Ring/Witness.lean), [Results](../Theseus/Library/Ring/Results.lean) | [ring_import.py](../tests/ring_import.py), [RingMixedSources.lean](../tests/RingMixedSources.lean) |
| 6 · Shared integer (2) | [cell.hpp](../examples/library/cell.hpp), [cell.cpp](../examples/library/cell.cpp), [cell_runtime.cpp](../examples/library/cell_runtime.cpp) → [CellLibrary](../Theseus/Library/Concurrent/CellLibrary.lean), [CellProgram](../Theseus/Library/Concurrent/CellProgram.lean) | [CellSyntax](../Theseus/Library/Concurrent/CellSyntax.lean) → [CellBody](../Theseus/Library/Concurrent/CellBody.lean) | [CellClient](../Theseus/Library/Concurrent/CellClient.lean) → [CellLink](../Theseus/Library/Concurrent/CellLink.lean), [CellSafety](../Theseus/Library/Concurrent/CellSafety.lean) | [CellWitness](../Theseus/Library/Concurrent/CellWitness.lean), [CellResults](../Theseus/Library/Concurrent/CellResults.lean) | [cell_import.py](../tests/cell_import.py), [CellRun.lean](../tests/CellRun.lean) |
| 6 · Shared FIFO (0 or 1) | [queue.hpp](../examples/library/queue.hpp), [parallel.cpp](../examples/library/parallel.cpp), [parallel_runtime.cpp](../examples/library/parallel_runtime.cpp) → [Program](../Theseus/Library/Concurrent/Program.lean) | [Contract](../Theseus/Library/Concurrent/Contract.lean), [FifoModel](../Theseus/Library/Concurrent/FifoModel.lean) → [FifoMethod](../Theseus/Library/Concurrent/FifoMethod.lean) | [FifoClient](../Theseus/Library/Concurrent/FifoClient.lean) → [FifoLink](../Theseus/Library/Concurrent/FifoLink.lean), [FifoVerified](../Theseus/Library/Concurrent/FifoVerified.lean) | [FifoWitness](../Theseus/Library/Concurrent/FifoWitness.lean), [FifoResults](../Theseus/Library/Concurrent/FifoResults.lean) | [parallel_import.py](../tests/parallel_import.py), [ConcurrentFIFO.lean](../tests/ConcurrentFIFO.lean) |

## Phase 1 · Storage, slices and modular calls

[Indexed storage](Logic.md#indexed-storage) distinguishes an exclusive
allocation ticket from cell permissions. The cell key includes its
block and index. The fragment describes the generation, phase, type
and value. [Lifetime rules](../Theseus/Logic/IndexedLifetime.lean)
retire and replace cells. [Slices](../Theseus/Logic/Slice.lean)
split and reassemble the permissions. Pointer formation permits an
endpoint where the load rule requires a strictly interior position.
The [reverse invariant](../Theseus/Library/Reverse/Invariant.lean)
tracks the two reversed ends and the shrinking middle. The operation
reserves `3 + length / 2` private blocks and requires an int length
and a valid non-null range, including for the empty case.
See [the proof steps](ReverseSteps.md) for empty and framed subranges.

The [header importer](HeaderImport.md) checks translation identity,
source and transitive dependencies, signatures, layout and definitions.
Use [the public component rules](../Theseus/Logic.lean) and
[method judgments](../Theseus/Logic/IndexedMethod.lean) for client
proofs. The [queue](QueueSteps.md) borrows initialized storage for
`0 < n ≤ 2^30`. This bound keeps signed addition in range. A full
push fails. Empty pop preserves its output. That output must be
disjoint from the borrow, but can be elsewhere in the same allocation. The
[frame rules](../Theseus/Library/Queue/Frame.lean) cover two disjoint
slices in one allocation. [Queue.Trace.run](../Theseus/Library/Queue/History.lean)
composes actual calls, including failures, under a cumulative block
budget. The [circular model](Circular.md) separates order from positions.

## Phase 2 · Dynamic owners and lists

[Allocation rules](DynamicStorage.md) distinguish successful allocation,
invalid bounds, a throwing initializer and model limits. The allocator
succeeds on supported in-range requests. Exhausting the machine does
not specify a C++ exception. [Inventory witnesses](../Theseus/Library/Dynamic/InventoryWitness.lean)
check the allocation and release projection of actual executions.

[UniqueInt](UniqueSteps.md) permits scoped access and ownership
transfer. Release hands the pointee to the caller. Replacing ownership
disposes of the old target and self-move preserves the owner.
[Flow.trans and Flow.exactly_once](../Theseus/Library/Unique/Flow.lean)
compose disposal evidence for each live object through discharge of its
ownership obligation. The [list representation](../Theseus/Library/IntList/Representation.lean)
owns distinct nodes recursively. The [call sequence](../Theseus/Library/IntList/Trace.lean)
records pop outputs and retains frames for the second list.
[In-place reverse](../Theseus/Library/IntList/Reverse.lean) preserves
identities. [Cleanup](../Theseus/Library/IntList/Destructor.lean)
accounts for the remaining nodes. See [the list guide](Logic.md#owning-lists).

## Phase 3 · Reallocation and rollback

[MiniVector](MiniVector.md) uses an initialized array of pointers.
Only its live prefix owns separately constructed [tracked objects](Tracked.md).
Spare slots are null. Requests are bounded by 1,048,576 elements.
The [growth plan](../examples/library/mini_vector.hpp) raises 71 for
controlled allocation failure or 72 for copy failure. Codes 73 and 74
reject excess capacity and a different plan. Ordinary allocation within
the model and nonthrowing destruction remain assumptions.

[The rollback caller](MiniCaller.md) checks reuse after failure.
[History.observe_failure](../Theseus/Library/Mini/FailureObserved.lean)
connects each eligible construction index to the count observed after
catch, with room for the counter and temporary objects. Copy preserves
the originals. Relocation makes all potentially failing allocations
before nonthrowing moves. A destructive throwing move is outside this
guarantee. [History.sequence](../Theseus/Library/Mini/HistoryRules.lean)
composes admissible calls to one vector with handlers and a cumulative
slot bound. [Exchange](../Theseus/Library/Mini/HistoryExchange.lean)
connects two disjoint vectors sharing a plan. [Trace](../Theseus/Library/Mini/HistoryTrace.lean)
accounts for replies, capacity charges, rollback and lifetime effects.
For the individual storage and destruction obligations, see the
[copy](../Theseus/Library/Mini/GrowAPI.lean) and
[move](../Theseus/Library/Mini/RelocateAPI.lean) postconditions.

## Phase 4 · Templates and iterators

[The selection table](Generic.md) distinguishes Clang's lookup,
instantiation and const checking from Lean's body correspondence.
[RefArray.generic](../Theseus/Library/RefArray/Implementation.lean)
exchanges handles to integers or nontrivial tracked objects at capacities
two and four. The caller owns the pointees. [Search.generic](../Theseus/Library/Search/Implementation.lean)
uses a common first-match specification for raw pointers and a cursor
class over int and unsigned selections. It preserves the surrounding
range. [Lifetime tests](../Theseus/Library/Search/Lifetime.lean)
distinguish retained positions from invalidated views. These results
apply to the selected instantiations and the explicit dictionaries.

## Phase 5 · Upstream ring_span

[The header](../third_party/ring-span-lite/include/nonstd/ring_span.hpp)
and [license](../third_party/ring-span-lite/LICENSE.txt) are pinned
verbatim. See [configuration and translation evidence](LibraryProbes.md)
and the [declaration inventory](Ring.md#checked-boundary), including
the standard primitive models and the empty popper's overlapping offset.
The two int clients share the same interface with the default popper,
assertions enabled and the power-of-two optimization disabled.

At positive capacity up to `2^32`, pushes keep the last `n` elements,
overwriting the oldest on full. The [automatic array entry rule](../Theseus/Library/Ring/ClientStart.lean)
has a tighter bound of `2^30`. Access to the ends and removal require a
nonempty window. [Mixed.sequence](../Theseus/Library/Ring/MixedSources.lean)
chooses each push overload independently and charges every temporary.
The [weighted traversal](../Theseus/Library/Ring/WeightedTraversal.lean)
uses valid positions through the unchanged window. It visits 3, 4, 5
and 6 in order. [The overwrite control](../Theseus/Library/Ring/Witness.lean)
rejects the front value predicted by a rejecting FIFO.

## Phase 6 · Scoped concurrency

[ThreadMachine](ThreadMachine.md) defines the supported fragment and
the successful synchronization assumptions. [The protected integer](ProtectedCell.md)
exercises the rules independently. [The FIFO proof](ConcurrentFIFO.md)
reuses the sequential contracts under the same mutex. The scheduler
interprets the checked worker scripts, argument passing and guard
lifetimes. The protected queue calls run under `Step p .all`. The
[concurrent adequacy theorem](../Theseus/Library/Concurrent/Adequacy.lean)
covers arbitrary finite paths, including blocked contenders. It excludes
races and global deadlock in this fragment. It gives no general scheduler
fairness guarantee. [History refinement](ConcurrentHistory.md) uses
unlock as the commitment point for success and failure. It covers
pending invocations, real-time order and producer identities. The
[teardown proof](../Theseus/Library/Concurrent/FifoCleanup.lean)
reaches an empty live store before returning the observed size.

## Checks and scope

The [clean reproduction](LibraryReproduction.md) lists commands for
building from a local clone, auditing the proofs and comparing
identical draws with the starting revision.

After `lake build theseus Theseus`, run
[`python3 scripts/library_imports.py`](../scripts/library_imports.py)
from the repository root. It verifies the upstream pins, regenerates all
46 library translations in a temporary directory and runs the read-only
import check. It compares the regenerated files with the checkout byte for
byte. See [shared inputs](LibraryReproduction.md#shared-inputs) for the
additional equality check on linked programs.

Use the [audit instructions](LogicAudit.md) for the public boundary,
version hashes and fresh kernel replay. The [engineering record](LibraryChecks.md)
separates corrected behavior and interrupted runs from successful
proofs. See [D71 and D72](../DISAGREEMENTS.md) for the named-pointer
assignment correction and the permitted difference in mutex order. [Ephyra](../fuzz/README.md) and the [concurrent suite](../fuzz/Concurrent.md)
run only on request. The C++20 LP64 profile, external synchronization
runtime, Clang elaboration, import translation and modeled primitives
remain part of the trust boundary. The theorems concern the imported
terms under the indicated Theseus semantics.
