# The selected ring-span-lite library

The [upstream pin and declaration inventory](LibraryProbes.md) identify
v0.7.0 at `b56600428d882f90e891bc15e0676d6c62f79a2d` and the
[Boost license](../third_party/ring-span-lite/LICENSE.txt). The
[header](../third_party/ring-span-lite/include/nonstd/ring_span.hpp)
is unchanged. Both callers use `<nonstd/ring_span.hpp>`, a positive
capacity, zero-initialized caller storage and the default popper.
The default template flag `CapacityIsPowerOf2` is false even for
the four-cell client.

## Reproduce

```sh
lake build theseus Theseus.Library.Ring.Links Theseus.Library.Ring.Layout Theseus.Library.Ring.Witness
lake build Theseus.Library.Ring.Constructor Theseus.Library.Ring.Destruction
lake build Theseus.Library.Ring.Client Theseus.Library.Ring.Operations
lake build Theseus.Library.Ring.CallerSites Theseus.Library.Ring.Recovery
lake build Theseus.Library.Ring.WindowVerified Theseus.Library.Ring.WeightedVerified
lake build Theseus.Library.Ring.Results Theseus.Library.Ring.MixedSources
lake env lean tests/RingMixedSources.lean
lake build Theseus.Library.Ring.ObserverSite Theseus.Library.Ring.IncrementRule
lake build Theseus.Library.Ring.NormalizeRule Theseus.Library.Ring.RotateRules
lake build Theseus.Library.Ring.ModelTests Theseus.Library.Ring.PushExamples Theseus.Library.Ring.PopExamples
python3 tests/ring_import.py
```

The [test driver](../tests/ring_import.py) validates the header and
license digests before importing. Pass `--write` to regenerate all
three modules and then check them again. To check the imports and run
the example directly, use the following commands.

```sh
set -e
root=third_party/ring-span-lite
(cd "$root" && sha256sum -c SHA256SUMS)
h="$root/include/nonstd/ring_span.hpp"
dir=Theseus/Library/Ring
bin=.lake/build/bin/theseus
set -- --include "$root/include" --instantiate examples/library/ring_selection.cpp
"$bin" import "$h" "$dir/Library.lean" --name Theseus.Library.Ring.library --library "$@"
"$bin" import examples/library/window.cpp "$dir/Window.lean" --name Theseus.Library.Ring.window --link "$h" "$@"
"$bin" import examples/library/weighted.cpp "$dir/Weighted.lean" --name Theseus.Library.Ring.weighted --link "$h" "$@"
"$bin" --link "$h" "$@" examples/library/window.cpp
"$bin" --link "$h" "$@" examples/library/weighted.cpp
"$bin" --all --coalesce --link "$h" "$@" examples/library/window.cpp
"$bin" --all --coalesce --link "$h" "$@" examples/library/weighted.cpp
```

Clang 22.1.2 elaborates C++20 for `x86_64-pc-linux-gnu`. Each
generated module records the version, flags, selected declaration
digest, input bytes by SHA-256 and all 206 transitive system files
by digest on the tested installation. Changing the target environment
can require a reviewed refresh. The controls check an appended header
comment, disabled assertions and a capacity-four specialization with
the final template argument changed to true, all on isolated copies.
An unchanged isolated copy must pass first. A separate configuration
probe verifies the default nonstd implementation, enabled assertions,
no tweak file, empty member layout and concrete default arguments.
Clang warns about a redundant qualifier in the unused upstream
`operator[]` at line 993.

## Checked boundary

The [selector](../examples/library/ring_selection.cpp) asks Clang for
the union of both clients' instantiations. Its function is excluded
from the [generated library](../Theseus/Library/Ring/Library.lean).
The [importer](HeaderImport.md) checks signatures and the bodies in
each independent client against the selection. The [link theorems](../Theseus/Library/Ring/Links.lean)
then compare the complete shared prefix of functions and records,
constant flags, entry point, absence of globals and uniqueness of
identities in the kernel.

| Checked evidence in `Theseus.Library.Ring` | Scope |
| --- | --- |
| `linkWindow`, `linkWeighted` | Both executables use the same imported library of 28 functions and 8 records. |
| `ring_layout`, `iterator_layout` | The imported span has size 32 with alignment 8 and offsets 0, 8, 16, 24 and 0. The iterator has size 16 with alignment 8 and offsets 0 and 8. |
| `popper_layout`, `popper_identity` | The standalone popper has size and alignment 1. In a fresh span reservation the pointer and empty popper have distinct block IDs at offset 0. |
| `witnessWindow`, `witnessWeighted` | From the respective initial state there is a path to normal 20 in [window](../examples/library/window.cpp) and to normal 50 in [weighted](../examples/library/weighted.cpp). |
| `verifiedWindow`, `safeWindow`, `onlyWindow` | Every reachable live state can step, every final state is normal 20. |
| `verifiedWeighted`, `safeWeighted`, `onlyWeighted` | Every reachable live state can step, every final state is normal 50. |
| [`window_iff`, `weighted_iff`](../Theseus/Library/Ring/Results.lean) | For any outcome `o`, `OutcomeOf window o ↔ o = .normal 20` and `OutcomeOf weighted o ↔ o = .normal 50`. |

The [layout proofs](../Theseus/Library/Ring/Layout.lean) use the
actual memory layout and reservation operations. The test driver
independently checks Clang's layout dump. Clang resolves constrained
overloads and templates. The modeled system primitives are the
reference-preserving `std::move`, the trivial boolean tags,
checked assignment traits and the failing branch of `assert`.
The three assertion sites remain in the deep embedding.

The [kernel witnesses](../Theseus/Library/Ring/Witness.lean) use the
fixed execution and its soundness theorem. The window result refutes
the prediction that a full push preserves 10 at the front and forces
return code 3. The weighted result refutes the prediction that iteration
still sees the first four elements and forces return code 30. The
[bounded deque campaign](../fuzz/README.md#overwriting-ring-clients)
checks both push overloads, overwrites, iteration and reuse.

## Automatic construction

[Fresh.exec](../Theseus/Library/Ring/Constructor.lean) proves the
[imported pointer-pair constructor](../Theseus/Library/Ring/CtorSource.lean)
for a direct contiguous range of positive length at most 2^32.
The [pointer rules](../Theseus/Logic/SliceDistance.lean) require a
strict bound for the address taken through the first pointer. The
one-past pointer is only subtracted, giving a representable signed LP64
difference and an exact conversion to the unsigned capacity field.
The [argument rule](../Theseus/Logic/CtorArguments.lean) checks all six
evaluation orders with the default popper materialized once.
The [member proof](../Theseus/Library/Ring/CtorBody.lean) initializes
the data pointer, size zero, capacity, front index zero and a separate
empty member. The enabled constructor assertion takes its left branch
because the selected template parameter is false. The computation
therefore skips the power-of-two helper at every capacity.
The statement reserves ten slots. On return the ring and five members
remain live, the default argument and three scalar parameters have
retired, and all prior blocks are unchanged. The adoption of the empty
member is the single lifetime observation.

## Lifetime and ownership

The [spatial constructor](../Theseus/Library/Ring/Borrow.lean)
takes an exclusive initialized slice and returns the empty ring.
The caller keeps its backing allocation ticket. Six private allocation
tickets and four scalar tickets are [issued together](../Theseus/Library/Ring/Tickets.lean).
The [public attachment](../Theseus/Library/Ring/Lifetime.lean)
preserves the cleanup obligation across changes in stored values and
allocation of unrelated slots. The [destructor proof](../Theseus/Library/Ring/Destruction.lean)
runs the popper cleanup followed by the four scalar member cleanups in
reverse declaration order. It retires exactly those ten private tickets
and returns every cell, including unused slots. The exposed relation
`Physical` connects each remaining logical element to its current
position in the returned slice. `Ring.spec` supplies these two lifetime
rules and all `Operations` through the same library link.

## Observer rules

[Four open invocation segments](../Theseus/Library/Ring/Observers.lean)
prove the selected `size`, `capacity`, `empty` and `full` bodies for
any program with the shared link certificate. They take an ordinary
continuation with room for one receiver slot. Each segment covers
all permitted argument and operand orders and exits the actual
`noexcept` barrier. The method retires its private slot. The original
memory prefix and the caller's scopes remain unchanged.

The [generic observer rule](../Theseus/Logic/Observer.lean) lifts
such a segment to an indexed Iris method over an arbitrary state.
The [count view](../Theseus/Library/Ring/CountRules.lean) uses two
live unsigned-long cell tickets. Its `Counts.size_spec`,
`Counts.capacity_spec`, `Counts.empty_spec` and `Counts.full_spec`
return both tickets and preserve an arbitrary independent resource.
They do not inspect the backing slice. The [application](../Theseus/Library/Ring/ObserverSite.lean)
checks a path from the imported window client's entry to its first
`empty()` call. It recovers the field bindings and live tickets,
establishes count 0 and capacity 3 and refutes count 1 there.

## Internal operations

The [LP64 rules](../Theseus/Logic/SizeArithmetic.lean) connect
unsigned addition, subtraction and remainder to natural arithmetic
under explicit bounds. They check wraparound at the maximum value
and the fault on a zero divisor. The [increment segment](../Theseus/Library/Ring/Increment.lean)
and [its Iris contract](../Theseus/Library/Ring/IncrementRule.lean)
cover the call to `increment_back_()` when space remains. The call
writes the count ticket once and preserves the capacity ticket and
any additional resources.

The [removal helpers](../Theseus/Library/Ring/Removal.lean) prove
the exact reference returned by `front_()` for an in-bounds head in
a live backing range and the value read by the default popper through
the xvalue cast. Both check invocation and scope exit and account
for the retired receiver slot. The popper borrows the element
reference without allocating a second parameter slot.

The [normalization proof](../Theseus/Library/Ring/Normalize.lean)
uses the [actual modulo overload](../Theseus/Library/Ring/Modulo.lean)
for all positive capacities. It checks all six argument orders and
[constructs](../Theseus/Library/Ring/TagConstruct.lean) the
`bool_constant<false>` temporary, projects its base and copies the
base into the `integral_constant` parameter object. The
[cleanup proof](../Theseus/Library/Ring/TagCleanup.lean) accounts for
all seven new storage slots. Four are the receiver and index parameters
of the two calls. Three are the derived object, its base and the
separate copy. The lifetime projection records one adoption at the
fresh base address even though the destructor is trivial.
[Counts.normalize_spec](../Theseus/Library/Ring/NormalizeRule.lean)
borrows just the capacity ticket and preserves this event in the
[invocation postcondition](../Theseus/Logic/ObservedInvocation.lean).

The [two head updates](../Theseus/Library/Ring/Rotate.lean)
execute the nested normalization with an ordinary continuation.
[Indices.rotate_spec and Indices.advance_spec](../Theseus/Library/Ring/RotateRules.lean)
give the exact write sets and restore all three metadata tickets.
A full push calls `increment_front_and_back_()`, which advances the
head while preserving the size. Pop calls `increment_front_()`,
which also decreases the size. Both leave eight retired slots and
one base adoption in the lifetime trace.

## Physical and logical sequence laws

[Model.trace](../Theseus/Library/Ring/Model.lean) simulates an arbitrary
legal sequence of logical operations with the physical array, size,
capacity and head. The window specification keeps the last N values
after appending. The physical step changes the head or count and
writes the new back slot. If full, that slot is the old head.
`Model.distinguishes_fifo` compares the result with the bounded FIFO
on the same full input when the arriving and outgoing values differ.
The model also proves the order of physical positions from offset
zero through size minus one, their distinctness, and the values at the
front and back. Empty pop has no legal transition.

The [regressions](../Theseus/Library/Ring/ModelTests.lean) include
capacity one, drainage and reuse, and both client windows.
`Indices.full_step` links the imported rotation helper to the new
metadata required by the model.

[Client.Mixed.history](../Theseus/Library/Ring/MixedHistory.lean)
composes the imported method contracts in the machine WP for any
finite legal sequence of pushes, pops, end reads, count queries and
complete visits. Its starting point is a live attached ring named
`d17`, with a separate frame, arbitrary operand stack and ordinary
continuation. A push uses either a representable literal temporary
or a separate borrowed integer cell. This rule selects the source by
value. The continuation gets the new abstract sequence, the frame, and each
query, end read and pop result on the stack. A visit reads the values
in order and discards each value after returning the borrow. Iterator
storage expires before the next command.

[Client.Mixed.sequence](../Theseus/Library/Ring/MixedSources.lean)
chooses each argument independently. A command gives the position,
the logical operation and, for a push from an lvalue, the name of the
source. The caller must be able to lend the current value of each
named argument from its frame, outside the ring and backing storage.
A named push returns that loan before the next command. A literal
push needs one additional slot for its temporary.

[RingMixedSources](../tests/RingMixedSources.lean) fills a one-cell
ring from a variable, overwrites it with a literal of the same value,
then overwrites again from the original variable. A complete traversal
and a pop leave the ring empty. The open caller recovers the variable
and observes the popped value, 11. The checked cost is 98 slots,
including 38 for traversal. Controls rule out arguments that alias the
receiver or backing storage. The [native comparison](../fuzz/tests/differential/ring.rs)
also uses a literal and a variable both holding 1 in a capacity-three
trace.

The [instruction contexts and budget](../Theseus/Library/Ring/Mixed.lean)
account for each new slot including temporaries and each length-dependent
scan. The proof assumes the resulting block count fits the machine
limit and the selected inequality operator has its imported method
classification. `Client.Mixed.reuse` checks a capacity-one sequence
that overwrites, iterates, drains, inspects, refills and reads both ends.
The two whole-client proofs below use their actual imported bodies.

## Overwrite proof

[Overload.push](../Theseus/Library/Ring/Push.lean) handles the real
`const int&` and `int&&` instantiations. The [entry proof](../Theseus/Library/Ring/PushEntry.lean)
keeps the distinct lvalue and xvalue loads and executes the call to
`full()`. The [branch proof](../Theseus/Library/Ring/PushStep.lean)
executes the selected metadata helper. The [back reference](../Theseus/Library/Ring/Back.lean)
follows the nested normalization for both orders of pointer addition.
The argument load precedes the left operand and the final assignment
writes the selected backing element. The non-full branch retires
11 slots and adopts one base. The full branch retires 18 slots and
adopts two distinct bases.

The [Iris rule](../Theseus/Library/Ring/PushRule.lean) takes a positive
capacity N at most 2³², a live instance, an ordinary continuation,
sufficient storage budget and a separate, disjoint integer argument.
The [representation](../Theseus/Library/Ring/Representation.lean)
owns all initialized backing cells, the data pointer, all three
metadata words and six owner tickets for the automatic ring and its
subobjects. The caller retains the backing allocation ticket.
The postcondition returns the argument, updates the sequence to the
last N elements after appending and preserves unrelated resources.

[Two applications](../Theseus/Library/Ring/PushExamples.lean) check
the fourth window push and sixth weighted push from reached states.
A checked prefix determines each entry, and the receiver determines
the fields. A [batch certificate](../Theseus/Logic/CheckedBatch.lean)
checks all 15 or 16 required tickets, including the caller's backing
allocation, before issuing them from an empty inventory. Substituting
41 for the actual argument 40 fails this check. Applying the same
rule for each overload gives logical windows `[20,30,40]` and
`[3,4,5,6]`. Each application leaves the remainder of its client as
an open continuation.

## Removal

The [entry proof](../Theseus/Library/Ring/PopEntry.lean) uses the
actual enabled assert at line 686. The call to `empty()` returns false
for every nonempty sequence, excluding the abort branch. The local
reference binds to the live cell returned by `front_()`.
[Rotation](../Theseus/Library/Ring/PopStep.lean) updates the head and
size while keeping that reference valid. The [pop segment](../Theseus/Library/Ring/Pop.lean)
handles both orders of evaluating the default popper's arguments.
It accounts for 12 retired slots and one adopted base.

The [public rule](../Theseus/Library/Ring/PopRule.lean) returns the first
element and replaces the logical sequence by its tail. Only the head
and size metadata can change. The [three applications](../Theseus/Library/Ring/PopExamples.lean)
identify reached invocations in `window.cpp` and prove results 20, 30
and 40. Each has the same physical backing values `[40,20,30]` and
retains the caller's allocation ticket. Each leaves the subsequent
client continuation open.

## Using the contracts

Import `Theseus.Library.Ring.Client` to use the [public call rules](../Theseus/Library/Ring/Client.lean)
without importing translated bodies. The [contract](../Theseus/Library/Ring/Contract.lean)
is parameterized by a live predicate and spatial ownership of a logical
sequence. Its footprint includes the addresses needed for separation
and precise write sets. No physical cell contents are exposed.

`Client.roundtrip` starts from any live, empty, positive-capacity ring
with a separate lvalue. It composes a push and a pop, yielding the
original integer and the empty ring again, preserving the argument,
caller frame and scope stack. The two methods consume 23 slots.
On a full ring, `Client.overwrite_one` yields the new value at capacity
one and `Client.overwrite` yields the former second value for any larger
capacity. Both full cases consume 30 slots. These applications use the
[composition rule](../Theseus/Library/Ring/ClientRules.lean) without
inspecting the library bodies.
The [implementation](../Theseus/Library/Ring/Operations.lean) builds
`Operations p concrete` from a single link. It supplies both push
overloads, nonempty pop and the four count queries without changing
the representation between calls.

## Shared client declarations and push expressions

[Client.start](../Theseus/Library/Ring/ClientStart.lean) allocates and
zero-initializes the automatic int array, issues the array ownership
and element tickets, forms both endpoints, and uses the public
constructor rule. [Source checks](../Theseus/Library/Ring/CallerSites.lean)
identify the exact shared statement shapes in the window and weighted
clients and the four literal pushes in the window.
[Client.pushMany](../Theseus/Library/Ring/LiteralPush.lean) handles
any finite list of representable literals with sufficient allocation
budget. The proof establishes the receiver both before and after
argument materialization. The machine evaluates the receiver first on
direct member calls. The proof accounts for the [temporary](../Theseus/Library/ScalarTemporary.lean) and its
retirement, and supplies the updated logical sequence and exact
remaining storage count to the continuation. This proof still requires
a separate proof of the caller's continuation.

[Client.verifyHistory](../Theseus/Library/Ring/History.lean) closes
the continuation for an arbitrary list of literal pushes followed by
a return of `pop_front()`. The premises require a representable
literal sequence, sufficient allocation budget, a positive array
extent at most 2³⁰ and a nonempty final window. The [cleanup](../Theseus/Library/Ring/ClientCleanup.lean)
uses the public destructor to regain all backing cells. It verifies
that the array is the only remaining allocation before expiring it
and consuming all of its tickets. This client uses only `Spec` and
the liveness recovery rule. Its first generated instantiation used
capacity one and returned 29 after pushing 33, 32, 31, 30 and 29.

## Iterator operations

The [cursor](../Theseus/Library/Ring/Iterator.lean) retains both scalar
subobjects, including their generation numbers and a pointer to the
parent span. [Dereference](../Theseus/Library/Ring/Dereference.lean)
requires a logical position strictly below the current size. It uses
[at_](../Theseus/Library/Ring/At.lean) and the normalization proofs to
return the address at physical position `(head + index) % capacity`.
The combined call consumes ten slots and observes one base adoption.
[Prefix movement](../Theseus/Library/Ring/IteratorMove.lean) returns
the same iterator by reference, updates only the index and permits
incrementing up to the one-past position or decrementing from it.
[Equality and inequality](../Theseus/Library/Ring/IteratorEquality.lean)
prove that the enabled assertion succeeds for iterators of the same
parent before comparing their indices. Equality uses one slot and
inequality uses two. The proofs cover arbitrary such iterator values
at the invocation boundary, including a borrowed second operand.

The [public iterator rules](../Theseus/Library/Ring/IteratorContract.lean)
are independent of the library bodies. [Their implementation](../Theseus/Library/Ring/IteratorRules.lean)
uses two iterator field tickets. Movement preserves the span and all
of its cells. Dereference returns the actual element ticket and a
separating implication for recovering the span with that same value.
`View.restore` performs the exchange. Both operations use the current
logical sequence, so the index bound comes from the current length.
`Cursor.unique` excludes a second parent or position at the same
machine state. `no_past_access` checks the one-past and zero boundaries.

[IteratorResult.endpoint](../Theseus/Library/Ring/IteratorEndpoint.lean)
covers a named begin, a temporary begin and a temporary end. Each
[linked definition](../Theseus/Library/Ring/IteratorSource.lean)
constructs its iterator directly in the result slot. The two
[constructor argument orders](../Theseus/Logic/CtorArguments.lean)
agree even when the nested size query runs before reading `this`.
The [reservation](../Theseus/Library/Ring/IteratorReserve.lean)
and [field initializers](../Theseus/Library/Ring/IteratorFields.lean)
respect the 16-byte object layout and set the index and parent
pointer. [Three promotions](../Theseus/Library/Ring/IteratorPublish.lean)
pass one cleanup obligation back to the caller. A begin occupies
seven new slots including a named reservation if present. An end
uses eight including the size query. Only the iterator and its two
members remain allocated. `IteratorResult.cursor` establishes the
position and pointer used by the operation proofs.

The [public creation contracts](../Theseus/Library/Ring/IteratorCreation.lean)
and [retirement rule](../Theseus/Library/Ring/IteratorLifetime.lean)
form the `Iterators` interface with the earlier movement and access
rules. [Named initialization](../Theseus/Library/Ring/IteratorNamed.lean)
includes transfer to the caller's enclosing loop scope.
[Temporary materialization](../Theseus/Library/Ring/IteratorTemporary.lean)
covers both the direct result used by back and the qualification
conversion before materialization in the weighted loop. Both preserve
the same result identity. [The five private tickets](../Theseus/Library/Ring/IteratorTickets.lean)
include the two field cells, both member owners and the class owner.
[Cleanup](../Theseus/Library/Ring/IteratorCleanup.lean) retires the
parent pointer and index in reverse order and preserves all storage
outside those three allocations. The [source regression](../Theseus/Library/Ring/IteratorSites.lean)
identifies the entire weighted traversal and distinguishes the two
forms of materialization.

## Front and back

[The source definitions](../Theseus/Library/Ring/EndSource.lean)
use begin and end respectively. [The position proof](../Theseus/Library/Ring/EndPosition.lean)
shows that back decrements the temporary end exactly once before
dereference. [Both calls](../Theseus/Library/Ring/EndCall.lean)
destroy their temporary before returning a glvalue into the backing
range. The receiver, constructor, iterator movement when needed and
dereference use 18 slots for front and 20 for back. The normalization
base is adopted at offset 14 or 16 respectively. Neither leaves an
allocation behind. The [shared spatial rules](../Theseus/Library/Ring/EndRule.lean)
require a successful logical lookup, hand out the actual cell ticket
and preserve the view through the same loan as iterator dereference.
[The linked contracts](../Theseus/Library/Ring/LinkedAPI.lean) use one
[API](../Theseus/Library/Ring/API.lean) for both hand clients.

## Generated callers

[History](../Theseus/Library/Ring/History.lean) composes the public
constructor, push and removal operations and scope cleanup for an
arbitrary positive capacity within the supported interval and an
arbitrary sequence of representable literals within the slot budget.
Its result is the head of the final logical window, provided that
window is nonempty. The [opt-in campaign](../fuzz/README.md) imports
each generated translation unit, proves the caller over abstract
contracts and closes it with the linked implementation. The audit
checks the separation between these two proofs.

## The sensor history

[The open caller](../Theseus/Library/Ring/Client.lean) takes
`Client.Provided`, combining the operation rules with liveness recovery
after an unrelated local expires. The [entry check](../Theseus/Library/Ring/WindowSite.lean)
identifies every statement in `main`. The [five guards](../Theseus/Library/Ring/WindowGuards.lean)
follow both operand orders of the comparisons. Front lends 20 and back
lends 40. Each read returns its ticket. The [first pop](../Theseus/Library/Ring/WindowSave.lean)
starts with a fresh reserved scalar and initializes it to 20. The two
remaining pops occur in order and return 30 and 40. Empty then holds.

[Client.verifyWindow](../Theseus/Library/Ring/WindowProof.lean)
starts with 12 block slots after construction. Two queries, four
pushes, another two queries, two loans and three removals, the saved
scalar and the final empty check bring the total to 147. The scalar
retires before the span. The span destructor returns the slice and the
array expires last. The [link proof](../Theseus/Library/Ring/WindowVerified.lean)
derives `VerifiedMain window (· = 20) (fun _ => False)` and
`NormalResult window 20` from the public caller and the linked API.
This includes exclusion of assertion failure and unexpected termination
for all finite executions. Reachability uses the separate witness.

## The weighted traversal

The [second caller](../Theseus/Library/Ring/Client.lean) takes the same
`Client.Provided` as the first. The [entry check](../Theseus/Library/Ring/WeightedSite.lean)
compares the complete statement list. The [member check](../Theseus/Library/Ring/WeightedVerified.lean)
proves `isMethod weighted unequalName = true`. This fact fixes the order of
the receiver and the explicit argument in the deep embedding.

1. [The first loop](../Theseus/Library/Ring/WeightedFill.lean)
   retains the integer ticket for `i` through the const-reference
   call. Increment occurs after the call and the loop scope retires
   the storage of `i`. The checked logical result is
   `insertMany 4 6 [] 1 = [3,4,5,6]`.
2. [The second loop](../Theseus/Library/Ring/WeightedTraversal.lean)
   maintains the suffix `xs.drop j` for any admissible input sequence.
   A [comparison](../Theseus/Library/Ring/IteratorGuard.lean)
   constructs and retires a fresh end iterator. A successful test
   gives `j < xs.length` before dereference. The [body](../Theseus/Library/Ring/WeightedBody.lean)
   accounts for both multiplication orders, returns the loan and
   updates the result and weight before advancing the named iterator.
   [Sum.fold](../Theseus/Library/Ring/WeightedFold.lean) connects
   the checked signed arithmetic to a left fold. For the four
   elements the partial sums are 3, 11, 26 and 50, with final weight 5.
3. [Iterator cleanup](../Theseus/Library/Ring/WeightedIteratorExit.lean)
   retires the named iterator and its fields. [The return proof](../Theseus/Library/Ring/WeightedProof.lean)
   reads the result, retires both accumulator objects, returns the
   backing slice through the destructor and expires the array.

The traversal consumes seven slots for the declaration, 21 per
element and ten for the last comparison. The entire program fits
within 224 slots, allowing the more expensive full case for every
insertion. The [linked proof](../Theseus/Library/Ring/WeightedVerified.lean)
derives `VerifiedMain weighted (· = 50) (fun _ => False)` and
`NormalResult weighted 50` from [the shared implementation](../Theseus/Library/Ring/Implementation.lean).
Neither hand client's universal result uses bounded execution.

## Complete finite searches

Both clients reached the expected result in the default depth-first
order but exhausted the 500,000 and 10,000,000 node budgets.
[Coalescing](../Theseus/Coalesce.lean) equal pending machine states
at the same depth completes both searches within 500,000 nodes.
The only modeled results are 20 and 50 respectively. These executable
checks complement the independent witnesses and symbolic operation
proofs.

## Scope

The owning ring, custom poppers,
const iterators, alternative specializations and other APIs are
outside the selected scope.
