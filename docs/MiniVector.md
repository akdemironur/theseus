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
It requires the final live inventory to be empty.

```sh
lake build theseus Theseus.Library.Mini.Links Theseus.Library.Mini.Witness
python3 tests/mini_import.py
```

See the [opt-in differential family](../fuzz/README.md#minivector-growth-and-rollback)
for deterministic replay and the distinction between complete and
bounded searches.
