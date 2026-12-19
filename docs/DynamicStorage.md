# Dynamic int storage

The physical rules under `Theseus.Library.Dynamic` derive execution
segments of the [existing memory model](Memory.md). They use ordinary
throwing allocation forms with a fresh positive block identity. The
allocator succeeds within the machine's bounds. A request must be for
fewer than 2³² elements, and there must be fewer than 2³¹ blocks at
reservation. Environmental allocation failure is outside this model.

## Successful allocation

| Rule | Covered syntax | Observation |
| --- | --- | --- |
| `new_scalar_uninit` | `new int` | one live indeterminate slot |
| `new_scalar` | `new int(x)` | one slot with the evaluated value |
| `new_uninit` | `new int[n]` | n live indeterminate slots |
| `new_array` | `new int[n]{...}` | explicit values followed by zeros |

Each theorem starts at the expression. The caller supplies a normal
evaluation of any bound and of the scalar initializer in the incoming
store. The array rule accepts any list of clauses with a proof of
`Clauses`, meaning each clause evaluates to its specified value without
changing the store, in every store. `Clauses.literals` supplies that proof
for representable integer literals. The initializer type's extent may
differ from the runtime bound.

`new_uninit` requires a continuation satisfying `Normal`. The allocation
instruction checks for a propagating exception in its result. An
uninitialized array returns directly into the supplied continuation.
An initialized array instead starts with an explicit clause or a suffix
fill. The normal value destinations used by C++ declarations meet this
requirement.

The uninitialized, scalar and initialized-array results have separate
`Allocated` proofs. These give exactly one appended dynamic block, the
previous scopes, storage kind and extent, and a family of indexed slots.
Indeterminate slots allow a first write. Reads require initialized values.
A zero-length array has no slots. Its base is still a non-null allocation
identity, equal to its one-past pointer.

## Failure and reclamation

`invalid_length` and `invalid_throws` cover a negative bound and a bound
shorter than the explicit prefix. A fresh length exception bypasses all
initializer expressions. The latter rule asks that the exception does
not escape cleanup of another exception. `cutoff` shows a valid bound at
the machine limit yields the unsupported result. It establishes no C++
allocation failure behavior.

For initialized arrays the active scope must exclude the fresh storage
identity from its existing owned list (`Scoped`). The machine adds
provisional ownership while building the prefix. `rollback` proves
retirement on scope exit while that provisional block is still present.
Successful publication removes the provisional entry. Exceptional
execution of arbitrary initializer expressions needs a separate proof of
the path to cleanup.

`delete` checks the allocation base, dynamic form, scalar extent when
applicable, and the `Plain` shape needed for a release with no destructor,
secondary whole-array view or recursively owned storage. `released_at`,
`released_other` and `released_stale` show the precise effect and failure
of subsequent access. `delete_null` covers both delete forms and changes
nothing after evaluation of its pointer operand. The tests restrict
invalid deletion and stale access to model-level controls.

```sh
lake build Theseus.Library.Dynamic.Bounds Theseus.Library.Dynamic.Delete
lake env lean tests/Dynamic.lean
```

## Linked dynamic reverse

`examples/library/dynamic_reverse.cpp` allocates five elements, reverses
the three interior elements through an offset pointer and saves the new
first interior value. It then deletes the whole array through the original
pointer and returns the saved value, 30. The header contains the same loop
as the automatic-storage example, at different source positions.

`Source.lean` checks the header's function body including its locations,
the independently imported caller's entry, and their link. `Witness.lean`
exhibits one terminating execution of this import. To reproduce the
freshness and execution checks from the repository root, run

```sh
lake build theseus Theseus.Library.Dynamic.Source Theseus.Library.Dynamic.Witness
cli=.lake/build/bin/theseus
hdr=examples/library/reverse.hpp
src=examples/library/dynamic_reverse.cpp
"$cli" import "$hdr" Theseus/Library/Dynamic/Library.lean --name Theseus.Library.Dynamic.library --library
"$cli" import "$src" Theseus/Library/Dynamic/Program.lean --name Theseus.Library.Dynamic.program --link "$hdr"
"$cli" --all --link "$hdr" "$src"
```

## Using the public Iris rules

Import `Theseus.Library.Dynamic.Rules`. Each rule lifts an expression
segment into the indexed heap and passes the caller's disjoint frame to
the continuation. See the [elaborated examples](../tests/DynamicRules.lean)
and [full signatures](LogicSignatures.md).

* `new_scalar_rule` and `new_array_rule` return a `published` postcondition.
  Separate the full allocation's `owner` from its `slice`. Give a callee
  the required range via `slice.split` and keep its neighbors and the
  owner. The proof of `Allocated.simple` supplies the physical descriptor
  for later deletion. `Simple.transport` preserves it under cell updates
  and calls with a `Changes` proof.
* `new_scalar_uninit_rule` and `new_uninit_rule` issue one live
  `.uninit` permission per element. Use `region.focus` to obtain a
  cell, apply `Indexed.Expression.assign` and return the written cell
  through the continuation. A readable int slice is the specialization
  `region.numbers`. A live unwritten int cannot be read.
* Rejoin all the elements before invoking `delete_rule`, or use
  `delete_region_rule` for mixed initialized and indeterminate elements.
  The matching scalar or array owner is consumed even at zero extent.
  Both rules record the hole in the live store. `delete_null_rule` leaves
  the store unchanged. `invalid_rule` raises a length exception and
  preserves existing allocations when the exception does not escape
  a pending cleanup.

`Indexed.borrow_cannot_free` refutes a proposed frame-preserving update
from the heap and a borrow alone. Allocate the inventory and issue both
resources, keep the owner as a frame during the proposed update, then
use `stale_owner` and Iris soundness. This argument covers even a borrow
of every element. The [split permission test](../tests/Slice.lean) checks
the same conclusion with two adjacent borrows. The zero-length instance
of `Allocated.borrow_cannot_delete` excludes freeing an empty array with
its empty slice alone.

## Verifying a dynamic reverse client

[Client.verify](../Theseus/Library/Dynamic/Client.lean) accepts a linked
entry, distinct local identifiers, three lists of representable integers,
a signed length bound and an indexed lookup in the expected result. Its
only callee premise is `Reverse.Spec`. The subrange may be empty, even at
one past the last element. Returning an element requires a valid index in
the full recombined array.

The proof groups the declaration and initialization together,
then follows the other four statements in order.

1. `start` executes the declaration. The physical `new_array` rule and
   `Allocated.issue` account for the dynamic block, while `fresh_region`
   accounts for the automatic pointer.
2. `invoke` uses the shared `Reverse.Client.invoke_expr` rule to split off
   the middle slice. It keeps the full allocation ticket, both neighboring
   slices and the pointer outside the callee. The contract reverses only
   the borrowed slice and the rule rejoins the three pieces.
3. `save` looks up a readable cell with the returned slice, proves the
   subscript read and initializes a fresh automatic integer.
4. `dispose` passes the full slice and array owner to `delete_rule`.
   `finish` loads the saved integer and retires both automatic objects
   via `finish_regions`. The closed scope proof checks that every live
   block has been accounted for after the earlier deletion.

`Link.lean` instantiates the abstract caller with the exact header
implementation. `safe` excludes faults, termination by exception and stuck
states from every reachable outcome. `Results.lean` combines this with the
independent witness to characterize the set of outcomes as exactly normal
return of 30.

```sh
lake build Theseus.Library.Dynamic.Results
lake env lean tests/DynamicLink.lean
```

## When an initializer throws

[The second client](../examples/library/array_rollback.cpp) constructs
one int, throws 17 while computing the second, and catches the int by
value. The outer `delete[]` never executes. The pending allocation is
retired during propagation. Its exception object survives until the
handler returns.

[`Rollback.unwind`](../Theseus/Library/Dynamic/Rollback.lean) is open
in the array length, number and values of completed clauses, failing
clause, unexecuted suffix, caller store and continuation. It starts at
a block containing the delete expression. A fresh lexical scope holds
only the rollback obligation. The bound and successful clauses preserve
the store. The `Raises` premise appends a fresh int exception without
other side effects. The proof excludes an exception escaping another
cleanup. The concrete throwing conditional discharges this premise with
room for both new blocks.

`Clauses.prefix_items` first reaches the exact scalar prefix.
`Arguments.propagate` skips the unexecuted stores, suffix fill,
publication and ordinary delete. The live store in `raisedPost`
contains a hole at the array index and a readable exception at the next
index. `Rollback.rule` preserves the entire prior heap and caller frame.
[The handler rule](../Theseus/Library/Dynamic/Handler.lean) binds the
exception by value, reads it through the named variable and retires both
objects. `finish` reaches a live return instruction whose store
`returned` has no remaining block, as proved by `empty`.

[The source link](../Theseus/Library/Dynamic/RollbackLink.lean) checks
the imported statements and proves `VerifiedMain` and prefix safety with
a false termination postcondition. The [independent witness](../Theseus/Library/Dynamic/RollbackWitness.lean)
has exactly one acquisition, one release of the same four-element
allocation and an empty live boundary. [The result](../Theseus/Library/Dynamic/RollbackResults.lean)
is exactly 17. Both this client and dynamic reverse check the event
projection separately from the symbolic proofs.

```sh
lake build Theseus.Library.Dynamic.RollbackResults Theseus.Library.Dynamic.Results
lake env lean tests/DynamicRollback.lean
python3 tests/dynamic.py
```
