# MiniVector storage and failure controls

[mini_vector.hpp](../examples/library/mini_vector.hpp) uses an array
of `Tracked*` slots and separate scalar allocations for live elements.
The table is contiguous. The elements can be at unrelated addresses.
Indexing returns a const reference, and clients may only use indices
below size. There is no contiguous `Tracked*` range.

At an ordinary method boundary the first `size()` slots own live objects
in sequence order. All remaining slots contain null. Zero capacity uses
a null table. A nonempty table comes from `new Tracked*[k]{}`, so all
pointer slots are live from the start. Every element comes from a
separate `new Tracked(...)`. Deallocation pairs scalar delete with the
element and array delete with the table. The machine expresses pointer
arithmetic in element units. Table indices are in range and the only
element address used in each scalar allocation is offset zero.

## Interface

A `GrowthPlan` must outlive every vector and tracked object that uses
it. A negative allocation or copy budget disables that failure. A
nonnegative budget counts successful attempts remaining before a throw.
The destructor counter saturates at the signed 32-bit maximum. Changes
to this external instrumentation survive a failed operation.

| Code | Cause | Effect on vector |
| --- | --- | --- |
| 71 | Allocation budget exhausted before acquiring a table or element | Unchanged |
| 72 | Copy budget exhausted during the element constructor | Unchanged |
| 73 | Requested capacity above 1,048,576 or append to a full vector at that bound | Unchanged |
| 74 | The inserted object refers to a different plan | Unchanged |

Code 71 is an explicit throwing branch. The ordinary model assumes
successful `new` once that check passes. The checks do not simulate
exhaustion of the host allocator or reinterpret a machine limit as an
exception. `at(i)` requires `0 <= i < size()`. `pop_back()` requires
a nonempty vector. A reserve request at or below the current capacity
does nothing. Append doubles a full positive capacity up to the limit
and starts at one on the empty vector.

Copy growth constructs a temporary vector and commits with move
assignment. This order allows an input such as `v.push_back(v.at(0))`
even during reallocation. A throw unwinds only the completed temporary
prefix, in reverse order, then frees its table. The original sequence,
capacity and references survive. Successful growth replaces the
element allocations. Without growth, append preserves old references.
Pop invalidates the removed reference and clear invalidates them all.

`reserve_move` acquires all placeholders before moving the first
value. Element move assignment, ownership transfer and destruction
are nonthrowing. A destructive throwing element move lies outside this
interface. Moving a vector transfers its table and leaves its source
empty with the same plan. A self-move leaves the vector unchanged.

## Checks

[vector.cpp](../examples/library/vector.cpp) catches a failed copy and
a failed placeholder allocation, checks a retained reference, appends
an aliased value and grows by moving. It returns 42. The checked import
and linked result witness are in
[Theseus/Library/Mini](../Theseus/Library/Mini/). `Mini.witness` proves
reachability of that result along one execution. The allocation check
compares the identities of tables and elements before state erasure.
It requires the final live inventory to be empty. The [rollback client](MiniCaller.md)
includes the public proof script, implementation link and safety proof.

[history.cpp](../examples/library/history.cpp) shares the first
client's declaration and push rules. It saves the address of the first
element, then uses only the vector as growth can invalidate that address.
It catches an over-limit request, grows by moving, clears and grows again.
The final capacity is 19. [History.verify](../Theseus/Library/Mini/HistoryClient.lean)
covers arbitrary scripts of representable nonnegative literal reservations,
clears, size reads and capacity reads after the two pushes. It assumes both
charge counters are disabled throughout, so modeled charge failures are
excluded for this client. The limit check remains active.

[Trace.capacity](../Theseus/Library/Mini/HighWater.lean) shows that
the final capacity is the largest in-limit request or the initial
capacity of two, whichever is larger. For a script of length `n` the
budget of `95 + slots 2 n + 2*n` bounds all machine storage, including
teardown. `History.complete` requires reclamation of all live storage
before the final jump. [History.clientNormal](../Theseus/Library/Mini/HistoryClientLink.lean)
gives safety and the result for every reachable finite prefix of the
imported client. An [independent witness](../Theseus/Library/Mini/HistoryWitness.lean)
supplies reachability. [History.reject_previous](../Theseus/Library/Mini/HistoryResults.lean)
uses that witness to reject the postcondition that retains capacity 12.

```sh
lake build theseus Theseus.Library.Mini.Links Theseus.Library.Mini.Witness
python3 tests/mini_import.py
```

See the [opt-in differential family](../fuzz/README.md#minivector-growth-and-rollback)
for deterministic replay and the distinction between complete and
bounded searches.

## Open proof interfaces

The public rule modules below depend on the state model and
the indexed logic. They can be imported without the library, the
concrete representation or a closed execution.

| Module under `Theseus.Library.Mini` | Caller rule | Append-only cost |
| --- | --- | --- |
| `Create` | `Constructor.use` starts a named vector with a live plan | 6 slots |
| `Read` | `Observers.readSize`, `Observers.readCapacity` | 1 slot |
| `Read` | `Observers.readAt`, `Observers.readAddress`, `Observers.readValue` | 2 slots |
| `NoGrowth` | `NoGrowth.apply` covers either reserve method when the signed request is at most capacity | 2 slots |
| `RemoveAPI` | `Remove.use spec.pop` removes the last element of a nonempty prefix | 2 slots |
| `RemoveAPI` | `Remove.use spec.clear` removes the full prefix, including the empty case | `2 * size + 1` slots |
| `DestroyAPI` | `Destructor.use` releases the elements, table and vector | `2 * size + 2` slots |
| `DestroyAPI` | `PlanDestructor.use` finally releases the shared plan | 0 slots |

The declaration leaves five object blocks and retires a private
receiver. Each read or in-capacity reserve retires every new slot and
preserves all prior blocks, including the plan and any other objects.
The constructor evaluates the plan reference in the state *after*
destination reservation. These rules require the indicated remaining
space under the machine's 2³¹-block limit.

`State.Borrow` relates one index to an element's identity and value.
`View.inspect` derives an actual member load from the current borrow,
layout and permissions. The no-growth client checks that this fact is
recoverable in the new store. The rule for a read does not license
access to an old address after growth. For disjoint replacements,
`State.Borrow.expired` rules out every index with the old address.

The two shrinking methods need the exclusive plan budget. Their postconditions
return the retained vector and updated budget, preserve the table allocation
and track each retired element block. `Expired` characterizes the old blocks
that changed from live to absent in both directions. The observed destructor
word is exactly `releases xs`, with no repetitions, even if the diagnostic
counter saturates. The physical loop proof uses the remaining prefix length
as a decreasing variant. It also applies to a vector in the destroying phase.

The destructor rule accepts any continuation. It observes the vector
destructor entry followed by the reverse element word. Its postcondition
releases the entire vector footprint and returns the plan budget. The
plan must outlive all objects using it. `tests/MiniDestroyUse.lean` composes
the vector and plan destructors and checks reclamation before the caller
resumes. `ScalarFields.teardown` proves reverse-order cleanup and final
retirement for arbitrary distinct direct scalar members.

### Checked temporary construction

`Growth.Constructor` in `GrowthAPI` applies to the private declaration
used by the growth methods. It accepts both possible evaluation orders
of the plan reference and capacity. A successful declaration needs
a capacity in `[1, 1048576]`, a legal budget with nonzero allocation
credit and nine machine slots. The result contains a distinct all-null
table and no live elements. Five vector blocks remain live, three private
slots retire and the ninth slot owns the table. `Growth.constructor` in
`GrowthRules` proves the source contract.

At zero allocation credit the same ninth slot holds the integer
exception `71`. The other eight provisional slots retire. The budget
and all earlier memory remain unchanged. `Growth.failure` checks member
cleanup without invoking a vector destructor. The public refusal rule
also closes the enclosing block, assuming its first local is the failed
declaration and unwinding targets that block. Its continuation receives
the exception rights. `Shared.restore`, proved by `sharing`, permits a
caller to recover another vector referring to the same plan while the
plan stays live. `tests/MiniGrowthUse.lean` checks a retained borrow on
both exits. These declaration rules cover the temporary itself.

### Move construction and assignment

The move constructor transfers the donor's complete item sequence and
table allocation to a fresh object and leaves the donor live and empty.
It needs six slots for the new root, four fields and the private receiver.
The reference argument must evaluate without changing the store.
`Transfer.constructor` in `MoveRules` issues the fresh permissions and
returns both objects. It does not require access to the plan budget.

`Transfer.assignment` in `AssignRules` provides separate rules for a
disjoint pair with one plan and for self assignment. The first retires
exactly the old destination's table and elements, records their reverse
destructor word and returns a reference to the destination. The second
uses one owner and keeps every element. `tests/MiniMoveUse.lean` checks
that the same element identity is readable through the new owner after
each transfer and remains readable across self assignment.

### Entering copy growth

`Grow.no_table` and `Grow.refused_post` cover the zero-credit branch
of `copy_and_grow` from invocation to caller propagation. All eleven
provisional blocks retire before the caller receives exception 71,
and each prior block remains unchanged. With positive capacity and a
nonzero allocation credit, `Grow.copy_prefix` establishes the loop
invariant including both vector owners, the shared budget and the
scalar index. It reaches the conditional append with a full copy of
the source sequence or reaches unwinding with the completed prefix.
`tests/MiniGrowPrefix.lean` checks both alternatives.

`Grow.attempt` composes the method entry, copy loop and cleanup for
a failed iteration. An allocation refusal consumes two private slots
before the exception and a copy refusal consumes seven. In either case
the caller receives the exception after the index, all completed copies,
the temporary table and its owning object have been retired. The
`RolledBack` effect excludes any other surviving allocation. The original
sequence, including the identities of all earlier borrows, is preserved.
`tests/MiniGrowRollback.lean` checks both failure schedules at every
proper prefix against the imported header.

`Grow.fill` also checks the conditional final append. A pointer into
the original vector remains usable until the assignment. A null
argument takes the reservation path with no extra charge. For example,
`tests/MiniGrowLast.lean` fixes the copy credit to the exact old length.
It proves that reservation reaches assignment while a push borrowing
the original throws 72 after copying all old elements. This includes
the reverse cleanup and restoration of the aliased borrow.

### Copy growth through caller return

`Grow.run` proves the entire `copy_and_grow` method over an arbitrary
linked program and gathered invocation. The requested capacity has to
be positive, within the limit and large enough for the desired sequence.
The argument can be absent, an existing element or a separate live source
using the same plan. The proof assumes an unused null block, an ordinary
continuation where cleanup does not escape, and room for at most
`9 * old_size + 24` new machine slots. All admitted paths restore the
caller's scopes.

`Transfer.Commit.finish` covers binding a local reference, the move
assignment, scalar cleanup and destruction of the moved-from temporary.
On success only the table and copied elements may remain in the new slots.
`Completed.invalidates` rules out every old element identity in the result.
The observed events consist of the old elements in reverse and the one
empty temporary. `tests/MiniGrowRun.lean` discharges both success cases
with disabled charge limits. Failure keeps the old storage and all
borrows. The element failure postcondition records retirement of the
temporary and every member of its prefix.

### Public growth rule

`Grow.implementation` in `GrowRules` proves `Grow.Spec` from `GrowAPI`.
An initial table refusal returns the original plan. Otherwise `Enough`
checks the remaining allocation and copy counters against the complete
requested length. Its true branch returns the new representation and
the debited plan with the old elements' destructor count. Its false
branch returns the original representation, the partial charges and
destructor count, and the exception rights. `Catch.exchange` proves
the underlying update for any covered batch and a fresh exception,
including one below later cleanup slots.

`tests/MiniGrowUse.lean` imports the public specification only. Both
tests pass an element of the old sequence as the final argument. On
success the client recovers the appended value and rules out the old
identity. On failure it uses the old borrow and frames the exception
rights through the continuation.

### Public calls that can grow

`ReserveAPI` and `PushAPI` describe the capacity-dependent branches.
Both reuse `Grow.post` at offset two. In `reserve`, the two private
blocks are the receiver and a signed integer parameter. In a full
`push_back`, they are the receiver and the computed next capacity.
`Wrapper.call` accounts for their retirement on both paths and composes
the private method rule with each evaluation order of the three actual
arguments. `tests/MiniPushUse.lean` exercises the public specifications
in isolation. It proves preservation of a borrow across a successful
in-capacity push and recovers the original vector and exception rights
after an excessive reserve request.

`Reserve.implementation` proves the entire signed request contract
from the imported body. An excessive request throws 73 before the plan
can be charged. A request at or below capacity leaves the storage
untouched. Growth copies exactly the current live prefix. Both
`Reserve.short` and `Reserve.excessive` also apply to the corresponding
paths in `reserve_move`. `tests/MiniReserveRun.lean` specializes the
linked proof to a partly affordable copy and a no-op request.

`Push.implementation` handles arbitrary size, capacity, credits and
sources sharing the same plan. Its growth proof uses the checked
doubling and clamping bounds, including the initial capacity of one.
The private `append` handles the in-capacity branch. In all cases
the reference can point into the vector. `Push.mismatch` separately
checks rejection with code 74 for a source from a different live plan.
`tests/MiniPushRun.lean` applies the linked contract at both sides of
the capacity boundary, including a failure on the final aliased copy
and growth where the new capacity is clamped.

The handler rule in `CatchBlock` enters a by-value integer handler and
returns to the enclosing code after read-only observations. The local
parameter has separate ownership from the exception. Both are retired
even if the handler calls methods with their own local slots. The
caller must exclude an enclosing continuation retaining the same
exception. `tests/CatchBlock.lean` checks the resulting framed rule.

### Preallocation and destructive transfer

[`Relocate.Spec`](../Theseus/Library/Mini/RelocateAPI.lean) is the
contract of [`reserve_move`](../examples/library/mini_vector.hpp#L127).
[`Relocate.implementation`](../Theseus/Library/Mini/RelocateRules.lean)
proves it over any linked program. The same signed length checks as
`reserve` run first. Let `s` be the old size. For growth the proof
requires the same bound of at most `2^31` total blocks after reserving
`9*s + 26` more slots. The copy counter is unrestricted.

| Allocation credits | Result | New slots including retired storage |
| --- | --- | --- |
| Zero | Table refusal with 71 and no destructor entry | 11 |
| Positive `i+1` with `i < s` | Refusal with 71 after constructing `i` destinations | `15 + 8*i` |
| Negative or greater than `s` | Success with fresh identities and the requested capacity | `16 + 9*s` |

`Relocate.preallocate` proves the first loop using the original
vector's length as its bound. Each iteration charges the plan, constructs
a zero-valued object and fills the next spare pointer slot. On failure
`Relocate.rollback` returns the old ownership including every borrow,
proves that the temporary owns no surviving block, and records its
destructor followed by the reverse prefix with no duplicate entry.
The exception object survives until the caller handles it.

`Relocate.move_loop` binds the two references on each iteration and
uses the [tracked assignment proof](Tracked.md). Its invariant records
the destination prefix, the zeroed source prefix and the remaining
source suffix. The index advances once per moved element.
`Relocate.complete` then invokes the vector move assignment, releases
the old dynamic footprint and destroys the empty temporary.
`Grow.Completed.invalidates` excludes every old element identity
from the published vector. These proofs use the actual nonthrowing
operations and the same assumption of successful physical allocation
within the stated bound as copy growth.

`MiniPreallocate` checks an arbitrary refusal index. `MiniRelocateLoop`
rejects retaining a nonzero moved value. `MiniRelocateUse` applies the
linked public rule at both failure sites and on successful growth.

### Arbitrary histories with caught failures

[History.sequence](../Theseus/Library/Mini/HistoryRules.lean) composes
a finite list of member expressions, each inside a separate
`try { expression; } catch (int code) {}`. The continuation runs after
the final handler. The caller discards each return value or caught code.
The [logical trace](../Theseus/Library/Mini/HistoryModel.lean) records
these replies, element identities, the failure budget, and the ordered
destructor entries observed during execution.
[History.implementation](../Theseus/Library/Mini/HistoryLink.lean)
supplies this public interface for every linked program.

The proof covers size, capacity, indexed access with a valid borrow,
push with a same-plan argument, pop from a nonempty vector, clear and
both forms of reserve. [Admits](../Theseus/Library/Mini/HistoryAPI.lean)
checks actual operand evaluation in each reachable state. A retained
reference may be used again if its identity remains live. Handlers
assume an ordinary continuation that holds no fresh exception. For
`n` calls starting with size `s`, the proof reserves
`n * (9 * (s + n) + 27)` additional machine slots under the common
bound. This conservative bound includes holes left by earlier calls.

[Trace.rollback](../Theseus/Library/Mini/HistoryTrace.lean) preserves
the entire original vector on a caught failure, including its table
identity and every borrow. Spent credits and destructor counts are
recorded separately. `Trace.no_leak` makes every fresh slot outside the
final dynamic footprint a hole. `Trace.conservation` also accounts for
surviving earlier allocations and untouched caller resources.
[History.script](../Theseus/Library/Mini/HistoryScript.lean) derives
admissibility for arbitrary interleavings of size, capacity, clear and
representable literal reservations, independent of the failure schedule.
`MiniHistoryUse` consumes only public rules, checks duplicate clear
and rules out code 74 under the same-plan contract. `MiniHistory` tests
the linked implementation.

[History.observe_failure](../Theseus/Library/Mini/FailureObserved.lean)
checks the public destruction counter after a growing copy reservation
throws and the caller catches the exception by value. Select any index
`i` below the old size and a new capacity within the implementation
limit. With allocation charges disabled, `i` copy credits lead to code
72. With copy charges disabled, `i + 1` allocation credits lead to code
71 because the table consumes the first credit. The read returns the
old destruction count plus `i`, assuming this sum fits in a signed int.
The temporary vector destructor runs once and its completed prefix is
released in reverse order, without duplicate entries. Every new slot
has expired and the saved references are still readable.
[MiniFailureIndex](../tests/MiniFailureIndex.lean) uses this rule from
the public contract and rejects both a shifted index and a wrong code.

[History.exchange](../Theseus/Library/Mini/HistoryExchange.lean)
composes a history on the destination, xvalue move assignment from a
separate donor, and a history on the moved-from donor. The two vectors
use one plan and disjoint allocations. A destination of size `s` can
run `n` calls before assignment and the donor can run `k` afterward
given `slots s n + 2*(s+n) + 2 + slots 0 k` additional slots. The proof
preserves the transferred allocation bytes, retires the replaced
destination storage, and leaves both vectors ready for a further
history. `MiniExchangeUse` reads a transferred element through the
recipient after donor reuse and excludes aliasing with a new donor
element. `MiniExchange` checks the linked ingredients and admissibility
of a moved-from reserve followed by a capacity read.

### Source linking

The implementation proofs `constructor`, `observers`, `noGrowth`, `removals`
and `destructor` take `Header.Linked library p` and work over an
arbitrary linked program. `planDestructor` uses implicit scalar cleanup
and needs no source body. `representation.read` recovers the concrete
fields, live prefix and null tail from physical layout plus the
separating permissions. `resources.covers` accounts for every key
on owned blocks. The counters have a separate exclusive assertion.
`Backing.at_result` requires a designated element in addition to a
valid table index. The one-past pointer has no cell permission.

These rules cover only the operations and branches above. The
closed 42 witness alone proves neither rollback nor the safety of
every execution.

```sh
lake build Theseus.Library.Mini.Creator Theseus.Library.Mini.NoGrowSteps Theseus.Library.Mini.Links Theseus.Library.Mini.RemoveRules Theseus.Library.Mini.DestroyRules Theseus.Library.Mini.GrowthRules Theseus.Library.Mini.Sharing Theseus.Library.Mini.MoveRules Theseus.Library.Mini.AssignRules Theseus.Library.Mini.GrowPrefix Theseus.Library.Mini.CopyRollback Theseus.Library.Mini.GrowRules Theseus.Library.Mini.ReserveRules Theseus.Library.Mini.PushRules Theseus.Library.Mini.RelocateRules Theseus.Library.Mini.HistoryScript Theseus.Library.Mini.HistoryLink Theseus.Library.Mini.HistoryExchange Theseus.Library.Mini.HistoryResults Theseus.Library.Mini.CopySchedule Theseus.Library.Mini.FailureObserved Theseus.Library.CatchBlock
for t in PointerBatch MiniStorage MiniLayout MiniConstruct MiniCreateUse MiniObservers MiniRead MiniNoGrow MiniReserveUse MiniRemoval MiniClear MiniRemoveUse ScalarCleanup MiniDestroyUse MiniGrowthAbort MiniGrowthUse MiniAssignment MiniMoveUse MiniTransfers MiniGrowFrame MiniGrowPrefix MiniCopy MiniGrowRollback MiniGrowLast MiniGrowRun MiniGrowUse MiniPushUse MiniReserveRun MiniPushRun MiniPreallocate MiniRelocateLoop MiniRelocateUse MiniHistoryUse MiniHistory MiniExchangeUse MiniExchange MiniHighWater MiniFailureIndex CatchBlock; do
  lake env lean "tests/$t.lean" || exit 1
done
```
