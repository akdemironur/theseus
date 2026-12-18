# Object storage and lifetime decisions

## Which runtime identities should an address distinguish?

[Ramananandro, Dos Reis and Leroy, POPL 2012, §§3.2–3.3](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
distinguish complete objects, their subobjects and the progress of construction.
The Lean model uses fresh allocation identities with an element index, reserving
identity zero for null. A record owns its scalar and class subobjects. A reference,
including a reference member, borrows the original location. Each owned subobject
has a parent and a byte offset. Following these links gives a stable path to the
complete object, even for a member of an array element's member. The same field
declaration in two instances names distinct storage. Comparing byte positions
does not allow pointer arithmetic across member boundaries.

Ramananandro's treatment of selection paths in §3.2 motivated a separate array
index and field ownership link. The current design uses the ownership links to
extend a temporary's lifetime when a reference binds directly to a nested
non-reference member. It never follows a reference into someone else's object.
See N4861 [`[class.temporary]`/6](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6).

The comparison point is C++20 working draft **N4861**,
[`[basic.life]`](https://timsong-cpp.github.io/cppwp/n4861/basic.life),
[`[dcl.ref]`](https://timsong-cpp.github.io/cppwp/n4861/dcl.ref) and
[`[expr.add]`](https://timsong-cpp.github.io/cppwp/n4861/expr.add).
A scalar has extent one. Array arithmetic permits the one-past position,
including a zero-length dynamic array's initial pointer. Dereference and
reference binding require allocated, in-bounds storage. Access to a value
also requires a live element. The null-plus-zero and null-minus-null
exceptions are explicit. Separate storage identities cannot be subtracted.
The fixed schedule chooses unequal when comparing a complete object's start address
to the one-past address of a different complete object. The `--all` search also explores
equality under [`[expr.eq]`](https://timsong-cpp.github.io/cppwp/n4861/expr.eq)/3.1.
An array element is a subobject, but its first element represents the array's
start address. See [`[basic.compound]`](https://timsong-cpp.github.io/cppwp/n4861/basic.compound),
[`[intro.object]`](https://timsong-cpp.github.io/cppwp/n4861/intro.object) and
the wording discussion in [CWG 2786](https://cplusplus.github.io/CWG/issues/2786.html).
The choice predicate requires distinct, allocated, nonempty complete
owners. A complete array has its element extent and, after `&a`, a
second extent of one for the whole array. Both refer to the same owner.
A zero byte offset alone would also accept a first data member or a first
row. Only the exact view linked from the complete array qualifies.
Cases involving the outer boundary of an ordinary nested subobject
remain outside this rule. See [D34](../DISAGREEMENTS.md#d34--a-whole-array-view-hid-a-permitted-equality).

For direct scalar members, lay out fields in declaration order, rounding each
start to its natural alignment. Both size and alignment are 1 for bool, 4 for
int and unsigned int, and 8 for long, unsigned long, pointers and reference
slots. Nested records use the maximum alignment of their fields, with the
size rounded up to that alignment and a minimum size of one byte. Comparisons
within a non-inherited object use the accumulated offsets. See
[the ABI layout rule](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#class-types)
and [D7](../DISAGREEMENTS.md#d7--adjacent-scalar-members). No complete
byte-level object representation is exposed. Non-default alignment, bit-fields and general
overlapping-field layout are outside this model. Scalar union members
use a separate shared slot.

## Which union member can be read?

A live automatic union can have no active member, as in `U u;`. The
[union state](../Theseus/UnionData.lean) records one active declaration at
most, as required by [[class.union]/2](https://timsong-cpp.github.io/cppwp/n4861/class.union#2).
A direct read requires that field's lifetime to have started and still
be current under [[basic.life]/7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#7).
This excludes reading another `int` at exactly the same location.
There are no struct variants with a common initial sequence here.

| Checked result | Scope |
| --- | --- |
| `defaultUnion_empty`, `UnionData.exclusive` | The initial state of a default-initialized union has no active field. Two successful reads from one state identify the same field and value. |
| `UnionData.overwrite`, `activate`, `reactivate` | A write to the current member preserves its generation. Starting a new member advances it. Switching away and back advances it twice, even for equal payloads. |
| `Memory.unionSlot_block`, `UnionSlot.publish_spec`, `commitUnion_spec` | The resolved slot refers to an existing block. The result of a scalar store has the same owner, scope bindings and neighboring blocks. Only the selected field returns a value. |
| `Examples.unionSwitch42`, `unionInactive`, `unionThrow42` | The kernel derives a successful switch back, a fault for the former member and a read of the surviving member after failed assignment. |

The block owns its variant. Ordinary scope retirement removes both at once.
There is no extra destructor or allocation for the member. The generic
store operation has no authority to select a field. See the [regressions](../tests/memory.lean).

## When does access stop being valid?

Automatic allocations belong to a lexical scope. A scope exit retires them,
leaving tombstones so that recycled variable names and recursive calls cannot
revive old pointers. Heap objects survive scope exit. Deleting null has no
effect. A non-null delete must address the beginning of live dynamic storage
and match the scalar or array form. A successful single-record new-expression
transfers the construction result and destructor registration from its temporary
scope to the heap without changing object or member identity. Single-object
delete checks the allocation before running the destructor and retires the
record and its owned members afterward. A record whose destructor has
started rejects a second delete even while its member storage remains live.
Reference members still refer to their original objects. Allocation models
successful allocation within the documented limits. Allocation failure,
custom allocators and general storage reuse remain outside the model.
The reserved non-allocating form below uses existing automatic storage.

These choices follow N4861
[`[basic.stc]`](https://timsong-cpp.github.io/cppwp/n4861/basic.stc),
[`[basic.indet]`](https://timsong-cpp.github.io/cppwp/n4861/basic.indet) and
[`[expr.delete]`](https://timsong-cpp.github.io/cppwp/n4861/expr.delete).
Indeterminate scalar contents remain distinct from zero. Reading one is UB
for the scalar types supported here. Copying a stale pointer retains its
identity. Dereferencing or deleting it is diagnosed as UB.

## What can an initializer observe?

In [the delayed write example](../examples/late_write.cpp), binding
references to the output, pointer and array does not read any value.
All supported local scalars first reserve a named slot. A rank-one
scalar array starts with a named block and an empty completed prefix.
The next step completes vacuous initialization for the entire declaration
without evaluating any expression. In [this example](../examples/default_cells.cpp)
the assignment through `p` changes only one cell, while `zeros[2]{}`
supplies zeros to both its cells. An [untouched neighbor](../tests/default_neighbor.cpp)
still has no determinate value. Repeating the suffix operation on a live
automatic array is rejected, including for a suffix of length zero.

The default-initialized cells are live. Reading one before the first
write yields an indeterminate-value fault. In [the braced](../examples/array_progress.cpp) and [parenthesized](../examples/paren_array.cpp) examples,
the local name denotes the new array throughout its initialization.
Each scalar initializer extends the row's completed prefix by one.
A later clause can modify an earlier cell. The current and later cells
cannot be read or assigned until their own initialization completes.
The prefix check also applies through aliases and to explicitly
initialized scalar rows of member arrays. Scalar members and their array rows begin in reserved storage. A later
sibling's slots cannot be accessed by an earlier initializer, including
through a saved pointer. A `fieldDefault` step makes an omitted scalar
or its array cells live without overwriting preliminary zeroes. See
[the sibling regression](../DISAGREEMENTS.md#d29--writing-to-a-later-member-during-initialization).

For a class array, `designate` permits an in-bounds slot to represent
the glvalue of a future element. Its address is already the array
identity and index. Selecting a member through a saved reference
resolves the original slot to the child object then present. A
non-static call checks its receiver even for a method that never reads a
field. See N4861 [[basic.life]](https://timsong-cpp.github.io/cppwp/n4861/basic.life),
[[basic.indet]](https://timsong-cpp.github.io/cppwp/n4861/basic.indet)
and [[dcl.init.aggr]/6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6).

## How does a named object acquire a lifetime?

Under N4861 [[basic.scope.pdecl]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl#1)
the variable's name is visible before the initializer runs. Under
[[basic.life]/1,6–7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1)
its address can already designate storage. These two facts do not imply
that an ordinary read, assignment or member call is valid. The
[scalar example](../examples/local_identity.cpp) saves the address through
a reference parameter. The [class example](../examples/self_reference.cpp)
passes a reference to the destination into its constructor. Both use the
completed object through the original alias.

`Storage` records ownership. `phaseAt` observes the block's state at an
allocation identity. It returns no phase for null or an unallocated index.
`cellPhase` refines the phase for each cell in a scalar array. Record array
elements have their own blocks and a stable array address.

| Phase | Meaning | Enabled operations in this fragment |
| --- | --- | --- |
| `reserved` | Storage exists before initialization completes | Address formation, binding a reference, and passing an alias |
| `constructing` | A class or array is being initialized | Access completed subobjects. Use the active constructor for dispatch. |
| `live` | Initialization has completed, possibly vacuously | Read a determinate value, write a modifiable cell, or start destruction |
| `destroying` | The class destructor has started | Use surviving members and the active destructor. A second delete fails. |
| `ended` | Destruction completed, or storage was released | A retained slot permits limited address use. A tombstone rejects indirection. |

The table describes a block and its own lifetime. Contents, including
an indeterminate scalar or a preliminary zero, are a separate property.
Constructor argument evaluation precedes entry to the constructor.
A failed argument leaves only the reservation to retire. A throw after
construction starts unwinds completed subobjects without registering
a complete-object destructor. The `register` step moves a completed object
to the front of the cleanup sequence. A nested temporary can complete
before the enclosing aggregate even though the aggregate reserved its
storage first. [D31](../DISAGREEMENTS.md#d31--nested-aggregate-temporaries-finished-in-a-different-order-from-allocation)
checks this order with two observable destructor effects.

In [the parenthesized example](../examples/paren_aggregate.cpp), the
`Guard` temporary is bound to a direct reference element. It appends 4
to the log at the end of the declaration. The holder appends 2 on block
exit. Extending the holder itself cannot lengthen this binding, as
[the expired read](../tests/paren_dangling.cpp) demonstrates in Lean.
A braced by-value subobject has its own binding rule. See N4861
[[class.temporary]/6.10](https://timsong-cpp.github.io/cppwp/n4861/class.temporary#6.10).

An initializer can retain several complete objects. In
[the reference-member example](../examples/recursive_lifetime.cpp),
the inner log and its holder keep independent storage. A pending mark
on a root changes neither its address nor the action list. If the next
element [throws](../tests/extended_failure.cpp), ordinary scope unwinding
still owns the log. After success, promotion moves all marked roots and
the destination in a single pass over each list. Repeated marks cannot
duplicate an action. Unmarked argument temporaries remain behind.
The [proofs](../Theseus/Extension.lean) describe both lists exactly.

The [array rollback example](../examples/rollback_reference.cpp)
needs a finer distinction before promotion. The second element fails.
The first destructor must still be able to use its reference. On each
successful attachment, the current scope orders the array's cleanup
before the marked referents from the completed prefix. An unmarked
argument stays ahead of that cleanup. A later initializer that throws
before attachment leaves any new marks in their original order.
[The ordering proof](../Theseus/GuardOrder.lean) keeps the older suffix
unchanged. It covers both object ownership and destructor entries,
including the case where the array guard is absent.

Storage-only owners, such as a materialized integer, have no destructor
entry. `Rollback.aligned` proves that deriving the destructor list from
the owners before or after reordering agrees if the projection retains
the array guard. The [mixed scalar and class check](../tests/memory.lean)
also tests the resulting interleaving of retirement and destructor calls.

A reference declaration has no result storage of its own. Its
`commitReference` instruction uses only the marks left by evaluation.
If a [conditional selects a local](../examples/selected_lifetime.cpp),
the returned address already belongs to a different scope. If a
[call returns an argument](../tests/glvalue_call.cpp), the address can
belong to the initializer itself. Neither address grants ownership.
With no marks the memory is unchanged. A later `bindOuter` records the
alias, then `leave` ends the remaining full-expression temporaries.

The model tracks the active construction branch for method calls.
[[class.base.init]/16](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#16)
requires the base initializers to have completed before a member call
from another initializer on that object. The check includes indirect
calls and an inherited method of an already completed base. An operation
using a value through a non-`this` alias during construction can have an
unspecified result under [[class.cdtor]/2](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#2).
Theseus uses the current contents and does not enumerate other such values.
The restrictions on designating a member of a future subobject are
discussed in [D30](../DISAGREEMENTS.md#d30--a-nested-aggregate-was-invisible-until-completion).

## When does subobject storage disappear?

N4861 [[basic.stc.inherit]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.stc.inherit#1)
gives a subobject the storage duration of its complete object.
[[class.dtor]/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
places sibling cleanup inside the enclosing destructor. The
[observer example](../examples/retained_address.cpp) computes `&d->b`
after `b` has finished destruction. The enclosing `D` is still being
destroyed. This address compares equal to the value saved before
teardown. [[basic.life]/6–7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#6)
also permits `&*saved`. Neither operation reads the former object.

`ObjectEnd` distinguishes two cases. For a member, base, row or element,
`finishDestruction` preserves the slot and its owner, clears the scalar
prefix and destructor obligation and sets its phase to `ended`.
Reads, stores, member selection on the destroyed object, calls and
further destruction fail. For the complete object, `endRecord` releases
the whole owned tree. The resulting tombstones also disallow indirection.
The two states share a phase. The block's presence records whether
storage still exists. Neither state permits revival by `markLive`.

A pending class element already belongs to the array's storage. If
the constructor throws, the earlier [completed elements](../tests/retained_pending.cpp)
can still designate its slot during rollback. Only the completed prefix
contributes destructors. Final release also visits the pending block.
When an [argument throws](../tests/retained_argument.cpp) before the first
element constructor starts, an in-bounds array index can still designate
the unbuilt storage until the owner releases it. Replacing array elements
or class subobjects remains outside the model.

## What survives a scalar replacement?

In [this example](../examples/replacement.cpp), `p` and `r` denote the
original `x`. The call `x.~I()` ends its lifetime. `&r` still compares
equal to `p`, while reading or assigning through either alias would be
undefined. The next `::new (&x) int{40}` reserves a new object and then
initializes it. A second placement replaces that live object directly.
The original name, pointer, reference and both placement results now
designate the final object. Its storage still expires at the original
scope exit. See N4861 [[expr.prim.id.dtor]/2](https://timsong-cpp.github.io/cppwp/n4861/expr.prim.id.dtor#2),
[[expr.call]/5](https://timsong-cpp.github.io/cppwp/n4861/expr.call#5)
and [[basic.life]/5–8](https://timsong-cpp.github.io/cppwp/n4861/basic.life#5).

| Operation | Phase after the operation | Generation | Value access |
| --- | --- | --- | --- |
| Declare `int x = 7` | live | 0 | 7 |
| Call `x.~I()` | ended | 0 | UB |
| Reserve the first replacement | reserved | 1 | UB |
| Complete `int{40}` | live | 1 | 40 |
| Reserve a second replacement | reserved | 2 | UB |
| Complete `int(41)` | live | 2 | 41 |
| Leave the declaring scope | released slot | absent | UB |

With [no initializer](../examples/placement_default.cpp),
`::new (&x) int` completes a new lifetime. The value is indeterminate
until a first assignment. An [early read](../tests/placement_indeterminate.cpp)
therefore fails for a different reason than a load during reservation.
An old reference may write the first value and a new pointer can read it.
Both `int()` and `int{}` instead supply zero at completion.

In [the retry example](../examples/placement_retry.cpp) generation 1
fails after incrementing a counter. The old value is already gone.
The pending commit becomes a cancellation, leaving the slot in the
ended phase at generation 1. The failed attempt never became live.
The handler still sees the increment and a copy saved before reuse.
It reserves generation 2 and reads 42 through the new pointer.
An [alias load during initialization](../tests/placement_read.cpp) or
[after failure](../tests/placement_failed.cpp) instead reports UB.

In [placement through a reference](../examples/placement_reference.cpp),
`alias.~I()` ends the lifetime of `x`. The first placement uses
`&selected` and throws. Its pending cleanup still names `x`. The
retry uses `&alias`, and the original pointer sees 40. Changing the
selector after binding has no effect, so `y` retains 2. The memory
check requires the owner's current address to equal the reference's
address, including the index. A reference never gains its own authority
to cancel the pending placement or release the block.

For [nested initializers](../tests/placement_nested.cpp), unwinding
visits the inner reservation first. Given distinct matching reservations,
[`PendingPlacements.unwind`](../Theseus/PlacementUnwind.lean) proves
two steps per slot up to the next intervening cleanup or handler. The
exception, operand stack, scopes and blocks outside those slots are
unchanged during cancellation. This describes a segment of propagation,
excluding effects before the throw and work done by subsequent handlers.

A complete automatic `int` has the same size, alignment and exact
location as its replacement. Neither object is a potentially overlapping
subobject. The frontend checks mutability on the original declaration.
The memory model checks the owner ID and the complete scalar slot,
including the distinction from `int[1]`. Scope exit retains its original
cleanup registration throughout. This does not establish correctness
for changes of type, const objects, user-defined placement forms or
`std::launder`.

## What survives replacement of a complete class object?

The [storage rules](../Theseus/ClassStorage.lean) cover a mutable automatic
class with ordinary scalar fields, scalar references and nested class
members. The store checks
the original declaration, record shape, field coordinates, containing
scope and its pending destructor. This check also runs when a continuation
resumes. The frontend separately establishes the source type and qualifiers.
See N4861 [[basic.life]/1,5–9](https://timsong-cpp.github.io/cppwp/n4861/basic.life)
and [[class.cdtor]](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor).

| Event | Complete object | Ordinary members |
| --- | --- | --- |
| Explicit destructor entry | Destroying | Still usable by the body |
| Destructor body exits | Destroying | Pending members run in reverse order |
| Member cleanup finishes | Ended | Ended, storage retained |
| Reuse before argument evaluation | Reserved, generation advances | Reserved, generations advance and values clear |
| Constructor starts | Constructing | Initialized individually in declaration order |
| Constructor returns | Live | Existing initialized state preserved |
| Argument or constructor throws | Ended after rollback | Completed members run, then all slots are ended |

The address of each ordinary field stays fixed. Under transparent
replacement a saved pointer can use its new value once the new member
is live. Reserving the owner clears reference bindings without changing
the referents. The [identity proofs](../Theseus/ClassIdentity.lean) show
that these operations preserve all other blocks and the list of exits.
They presume the checked slot shape and successful transitions. They
do not establish that every possible input store is well formed.

In [the nested example](../examples/class_member_replacement.cpp), the
object owns a row, which owns an entry. The entry refers to a separate
log. [The shape check](../Theseus/ClassShape.lean) follows only owned
fields. It checks parent, offset, type, declaration order, destructor
markers and distinct block identities. Every child was allocated after
its parent. The recursion bound is the number of record definitions plus
one. It suffices for an acyclic chain of by-value members. References can
point back into the tree without introducing ownership cycles.

[Reservation](../Theseus/TreeTransition.lean) resets every descendant
before the first argument. [Reentry](../Theseus/MemberReentry.lean) starts
each member at its retained coordinate. A started member has rollback
responsibility in the current scope. On completion, the owner acquires
its destructor, including an empty marker for a trivial member. Publication
requires every descendant to be live and every class member adopted.
[The invariants](../Theseus/TreeInvariants.lean) preserve the checked
tree, field coordinates, unrelated blocks and original lexical exit.

[Cleanup](../Theseus/MemberCleanup.lean) pushes actions in declaration
order so the last completed member executes first. Ordinary destruction
releases complete storage. Explicit destruction and failed replacement
instead schedule `finishClass` after the actions. If a child throws, the
remaining actions stay ahead of that guard. The guard retires the tree
without rescanning it. The [step proofs](../Theseus/NestedLifetime.lean)
cover scheduling and resumption given the checked phase and shape at each
guard. Arbitrary user code between guards may fail to terminate.

An [eligible local reference](../examples/class_reference.cpp) selects the
complete slot through its existing binding. Its own scope has no claim
on that storage. A distinct checked class cannot share any ordinary
field with the selected owner. Each field's parent coordinate identifies
just one complete block. Reference members can still alias shared data.

[Every checked descendant](../Theseus/TreeSeparation.lean) has a
parent inside the same tree. Following that chain recovers its unique
complete owner. Two distinct trees can share a reference target while
keeping disjoint owned blocks. [The path proofs](../Theseus/TreeLocal.lean)
preserve the other tree's member actions in the same order as well as
its keys and storage. User code can still change shared data, as the
[order example](../examples/tree_order.cpp) illustrates.

A completed declaration has one lexical exit. An explicit destructor
or unsuccessful placement leaves an obligation at that position for
a nontrivial destructor. The source location is recorded in `owedAt`.
A retry clears it when reserving a new generation and installs it again
if construction fails. A missing replacement is diagnosed when cleanup
reaches that implicit call, so a handler inside the scope can repair
the object. A trivial destructor leaves no such obligation. No other
type, nested object, array element, base or overlapping member can be
a placement destination here.

## How are member construction and destruction ordered?

For the [single-root class-table fragment](Lifetime.md#storage-and-phases),
every reachable record has a path to the sole automatic owner.
[Release](../Theseus/LifetimeRelease.lean) follows actual owned bindings
through increasing block numbers. It reaches failed and unstarted slots
even though those slots issue no destructor actions.

For [validated core programs](CoreLifetime.md), each tracked block has
its own unique automatic ancestor. [Forest.separated](../Theseus/OwnedForest.lean)
excludes sharing an ordinary descendant between roots.
[Frame.one_tree](../Theseus/OwnedFrame.lean) protects the other trees'
blocks and registrations at a live transition. Different owners can
refer to the same external integer, so their writes may still interact.

The [object-model study](https://gallium.inria.fr/~tramanan/cxx/) motivates
keeping object storage, initialized contents and pending cleanup separate.
The store reserves data member slots in declaration order. A reference
starts unbound. A nested class member receives its identity before the
first initializer and constructs directly in its reserved slot. Completion
transfers cleanup responsibility to the enclosing record. For scalar and reference fields, memberwise copy or
move reuses reference bindings and copies scalar values. A nested class with
a nontrivial copy or move must run the corresponding constructor.
Constructor and destructor bodies execute in the control machine. Its
successful construction path registers a destructor in the scope. Scope
actions run newest first. The enclosing destructor body runs before direct
member cleanup, which follows reverse declaration order. Each child repeats
this procedure for its own members. Reference slots schedule no cleanup.
Intervening scalar storage expires before an older destructor can observe it.
Moving ownership of a temporary into the enclosing scope preserves its
identity and moves the cleanup action with it.
The destination binding is installed while argument temporaries are still
alive. If a reference is returned through a function, the temporary can
expire just after the binding completes. Later access is checked separately.

The C++20 checks are N4861
[`[class.base.init]`](https://timsong-cpp.github.io/cppwp/n4861/class.base.init),
[`[class.dtor]`](https://timsong-cpp.github.io/cppwp/n4861/class.dtor),
[`[class.temporary]`](https://timsong-cpp.github.io/cppwp/n4861/class.temporary)
and [`[stmt.return]`](https://timsong-cpp.github.io/cppwp/n4861/stmt.return).
The lifetime and storage of a class object are distinct. Its lifetime ends
when its destructor starts. Access during the body is governed by
[`[class.cdtor]`](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor).
The store keeps members available to the destructor body and separately
guards against a recursive delete. The conversion check below covers
derived-to-base pointers and references. General construction-phase
access checking remains outside this model.

### Which lifetime does a pending destructor target?

For a [failed constructor with direct class members](Rollback.md), each
transfer records an address, generation and destructor. The two failure
steps issue the reverse list. Across an actual destructor body the
protected sibling blocks retain their generations, even if a shared
referent changes. A [cut inside the body](../Theseus/RollbackCut.lean)
has a suffix of still-live obligations. The command itself holds no
generation, so this argument requires the frame proof.

For [retained lexical cleanup](../Theseus/LexicalCleanup.lean), the
declaration persists across reuse of a complete automatic object.
Every reservation advances the generation. Only a live original or a
published replacement can enter its implicit destructor. Reaching the
command with an unrepaired retired object yields UB. These arguments do
not cover arbitrary overlapping storage or replacement of an active
sibling during rollback.

The [cleanup ledger](Ledger.md) derives the reservation count and latest
publication from the observed prefix. In [the translated retry case](FixtureProofs.md),
the same saved address reads the live tag of generation 1 or 2. Both
paths retain the original position of `x`'s implicit call behind `y`'s.

## When do two inheritance paths identify the same base?

The distinction between repeated and shared paths in
[Ramananandro, Dos Reis and Leroy, §3.2](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
answers a question that field names alone cannot resolve. In a non-virtual
diamond, each intermediate base owns its own copy of the common ancestor.
In a virtual diamond, both paths reach the same ancestor. A class can even
contain both kinds at once. N4861 [`[class.mi]`/4](https://timsong-cpp.github.io/cppwp/n4861/class.mi#4)
requires a distinct subobject for every non-virtual occurrence and one for
each distinct virtual base type in the most-derived class.

The translator supplies typed synthetic slots for direct non-virtual bases
and for the ordered virtual-base closure. A base receives the identity of
the most-derived record before its constructor runs. A nested data member
or array element starts its own hierarchy. This is why the inheritance link
is separate from the storage owner. On a non-virtual conversion step, the
current record supplies the next slot. On a virtual step, the most-derived
record supplies it. Clang's selected path determines which step to use.
Both pointer and glvalue conversions preserve subobject identity, and null
converts to null under [`[conv.ptr]`/3](https://timsong-cpp.github.io/cppwp/n4861/conv.ptr#3).

N4861 [[class.cdtor]/3](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor#3)
constrains when the conversion may occur. The source and each intervening
base derived from the target must have started construction and must
still be undergoing construction, alive or undergoing destruction.
The target itself can be pending. The store reserves its identity when
the parent starts construction. A constructor can receive the address
of its own destination. Reading its members before it starts still fails.
A failed initializer leaves no completed base destructor to invoke.

In a virtual diamond, checking only the selected shared slot would miss
a pending sibling. [D32](../DISAGREEMENTS.md#d32--a-base-conversion-needs-both-storage-identity-and-a-valid-path)
compares a conversion from the whole object with one from a completed
branch. The narrower conversion examines only that branch. Construction
and destruction have [separate](../tests/inplace_base_cross.cpp)
[regressions](../tests/inplace_base_expired.cpp). An [ended direct
target](../tests/retained_base.cpp) retains its address while an
[ended intermediate](../tests/retained_intermediate.cpp) prevents
conversion through that branch.

Only the most-derived record owns the virtual slots. They precede direct
non-virtual bases in depth-first left-to-right initialization order, with
each virtual base appearing once. Ordinary members follow the direct bases.
The reverse cleanup queue therefore visits each completed base once, even
when several paths reach it. See [`[class.base.init]`/13](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13)
and [`[class.dtor]`/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14).

The inheritance link answers which object owns a shared base. Virtual calls
during construction or destruction must also account for the currently active
constructor or destructor under [`[class.cdtor]`](https://timsong-cpp.github.io/cppwp/n4861/class.cdtor).
That selection belongs to the control machine. The store makes no promise
about vtable pointers, empty-base optimization, tail-padding reuse or exact
base offsets. Relative byte comparison stops at an inheritance boundary.
The interpreter can reject a one-past comparison that would require these
layout details.

## How does an array acquire and release its elements?

Following N4861 [`[class.init]`/3](https://timsong-cpp.github.io/cppwp/n4861/class.init#3),
[`[class.dtor]`/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
and [`[except.ctor]`/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3),
the array records the element count, a prefix of completed objects and at
most one pending constructor destination. This separates initialization in
progress from the obligations of exceptional cleanup. Reserving an array does
not immediately allocate a list as long as its bound.

A pointer to an element uses the array identity and index, including when
obtained from `this` during construction. Indirection resolves that location to
the element's record block. Its fields stay in independent storage. Each
successful constructor extends the prefix by one. A failed constructor's own
completed members require cleanup, while the array itself schedules only its
completed elements, last to first. This avoids calling a complete-object
destructor for the failed element. For a prefix whose elements occupy
separate storage from the incoming child and parent, `attachElement_cleanup`
proves that the new cleanup plan consists of the child's action followed
by exactly the old plan. The continuation stores the unexecuted tail,
including if an element destructor throws. Querying the prefix again during
teardown would include already visited elements. A completed automatic array
retains lexical ownership. A dynamic array sheds its lexical rollback
obligation on completion. Only a matching `delete[]` at its start can
release it. A zero-length dynamic array has no
dereferenceable elements.

[Exact event tests](../fuzz/README.md#lifetime-observations) check
instrumented array histories independently of the cleanup plan. The
[checker proofs](../Theseus/TraceCheck.lean) characterize the word
emitted so far and the word accepted at the end. These proofs say
nothing about which cleanup actions the machine actually executes.
In particular a recorded generation is a test label. The object key
that authorizes a cleanup request is a separate question.

For an initialized scalar `new[]`, `reserveScalarArray_spec` gives a
fresh dynamic block under construction with completed prefix zero.
Each explicit clause writes one cell. `fillScalarTail_dynamic` completes
the exact remaining suffix. `releaseScalarArray_spec` preserves the block
and returns ownership to the caller only for a live, deletable array.
If initialization throws, `leave_dynamic_array` retires a block still on
its owner's list even with newer temporaries in front of it. This lemma
assumes that the scope owns the block at exit. The exception raised by
[an invalid bound](../tests/array_bound_rethrow.cpp) has its own identity
outside that list. `newLengthException_fresh` also checks final retirement.

An array-valued field has its own block linked to its parent at a fixed byte
offset. Layout uses the alignment of one element and the count times its
padded size. The array's address is available before its first initializer.
Each scalar initializer writes to its destination before the next expression
runs. An omitted scalar member without an initializer stays indeterminate.
A braced list instead zero-initializes its missing suffix after the explicit
expressions. The store uses a sparse fill for that suffix.

For a class array the enclosing object owns the prefix from the start.
No temporary or constructor scope acquires an extra array cleanup. If
element `i` throws, its completed children unwind first, then elements
`i-1` through `0`, then earlier members. The incomplete element and
enclosing object have no destructor body to run. A completed member array
remains at the same address when the enclosing object moves to the heap.
See N4861 [`[class.base.init]`/7](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#7),
[`[dcl.init.aggr]`/4–5](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#4)
and [`[except.ctor]`/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3).

## Which array bounds apply to a pointer?

In `int a[2][3]`, each row has its own three-element block. The block
for `a` has two slots at a stride of 12 bytes. The one-past pointer
`a[0] + 3` compares equal to `a[1]` but cannot be dereferenced or
subtracted from `a[1]`. A pointer to a row instead belongs to the
two-slot array, so `&a[1] - &a[0]` yields one. A reference aliases
the exact array block, retaining its bounds and owner.

Unary `&a` needs an extent of one whole array. The first such expression
creates a cached view with a single entry pointing to the original
array and a stride of 24 bytes. Its lifetime ends with the backing
array. A row already has an enclosing array, so `&a[0]` needs no view.
Only the backing array owns its elements and runs their destructors.
See the [layout decision](../DESIGN.md#where-does-a-row-end) and
[pointer regressions](../tests/matrix_pointers.cpp).

An automatic matrix keeps its owner in the lexical cleanup stack. A
dynamic one has the same protection during construction. Once all rows
succeed, the outer allocation leaves the lexical cleanup stack. Its
dynamic storage and every row and element location stay unchanged. Only a matching `delete[]` of
the original allocation can release it. A zero runtime bound creates
a deletable pointer with no accessible rows. The [empty array](../examples/empty_rows.cpp)
still passes through reservation and completion, even if there is no filler. A runtime bound smaller than the number of explicit
rows raises a length exception before construction. Ordinary allocation
is otherwise assumed to succeed within the model's limits. See N4861
[[expr.new]](https://timsong-cpp.github.io/cppwp/n4861/expr.new) and
[[expr.delete]](https://timsong-cpp.github.io/cppwp/n4861/expr.delete).

## Which object survives a rethrow?

N4861 [`[except.throw]`/3–4](https://timsong-cpp.github.io/cppwp/n4861/except.throw#3)
and [`[except.handle]`/15–16](https://timsong-cpp.github.io/cppwp/n4861/except.handle#15)
distinguish the exception object from a handler's parameter. Throwing an
integral value creates independent storage outside the lexical ownership
stack. A by-value catch copies its value, while a reference catch aliases
the exception. A rethrow preserves the same location and any changes made
through the alias. The machine retires this storage after the last handler
exits without rethrowing. User code cannot release it with `delete`. The
model excludes `std::exception_ptr` and cross-thread propagation.

For a [class prvalue](../examples/class_exception.cpp) the constructed
result is the exception object. `Completed` requires its own live,
complete block in the current scope and a registered destructor.
`transfer` detaches that block and exit action, leaves the other
temporaries in place and records the destructor on the exceptional
owner. The constructor's [saved pointer](../tests/exception_matching.cpp)
still designates the object observed in the handler. Ordinary scalar
`new` of a record uses the same operation with dynamic ownership.

An active outer handler or pending propagation of the same object
keeps it alive. The last handler schedules its destructor after leaving
the handler scope. The marker has already gone, so a [bare rethrow
from that destructor](../tests/exception_dtor_rethrow.cpp) can see the
next outer handler. An empty destructor name still runs field cleanup.
A fresh throw of the same type creates a different object. Unwinding
then cleans up the older exception before activating the new handler
unless another active handler still holds it.

[Exception search](../Theseus/ExceptionSearch.lean) checks a fresh
exception before any more stack cleanup. A matching handler inside a
destructor can [finish normally](../tests/class_cleanup_caught.cpp).
Crossing a suspended exception instead causes immediate termination
under N4861 [[except.terminate]/2](https://timsong-cpp.github.io/cppwp/n4861/except.terminate#2).
The [boundary proofs](../Theseus/UnwindBoundary.lean) include rethrows
and invalid runtime array bounds. They assume the model's existing
exact-type and catch-all handler matching.

## How does a wide integer preserve a pointer?

N4861 [`[expr.reinterpret.cast]`](https://timsong-cpp.github.io/cppwp/n4861/expr.reinterpret.cast)
requires a round trip to the same pointer type through a sufficiently wide
integer. The implementation-defined numeric token is `2^32 * block + index`.
The model limits both the allocation number to less than `2^31` and the
element count to less than `2^32`, so the token fits a signed LP64 long,
even one past the array. Larger allocations are unsupported. Null maps to
zero. The inverse validates the allocation, index and requested pointee type.
These numbers represent abstract addresses and have no promised relationship
to native byte addresses. The frontend conservatively rejects casts of
pointers to const into integers because the runtime type tags erase cv
qualification.

## Local checks

Run `lake build Theseus.Unions Theseus.ArrayDeclaration` and `lake env lean tests/memory.lean`.
The latter checks 240 concrete cases. The full axiom audit in
[`tests/Audit.lean`](../tests/Audit.lean) includes the following results.

| Theorem | Guarantee |
| --- | --- |
| `arrayDeclaration_iff`, `arrayPreparation_iff`, `arrayRoute_iff` | Direct and temporary scopes, bounds checks and row selection match the executable setup in both directions. |
| `ArrayDeclaration.bound`, `Memory.beginArray_scopes` | A successful start binds the array before element evaluation. Preparing nested rows preserves the lexical scopes. |
| `ScalarItems.ordered` | Each explicit clause precedes the store to its own index. The suffix fill starts at the next index and preserves the continuation. |
| `defaultDeclaration_iff`, `scalarTail_iff` | Reservation and completion agree with their separate rules on success, malformed inputs and memory errors. |
| `DefaultDeclaration.completes`, `Memory.vacuousLocal` | From a successful reservation and a nonempty initial block table, two steps give a fresh, named live object. Prior storage is preserved. Every cell permits a first write. |
| `Memory.reserveLocalArray_before`, `Memory.reserveLocalArray_default` | A future cell rejects access, a completed cell rejects indeterminate reads, and its first write leaves neighboring cells unchanged. |
| `Memory.fillScalarTail_auto` | The prefix must match the requested start. Completion of an automatic array consumes that permission. |
| `scalarStore_iff`, `storeItem_live_iff`, `storeItem_progress_iff` | A store consumes the top operand and continues at precisely the next pending index, given a present non-null block, an in-bounds index and a tracked prefix. |
| `Memory.initItem_prefix`, `Memory.initItem_advance` | For a constructing block the prefix advances by one, preserving earlier reads, all other cell contents, lexical bindings and unrelated storage. Later cells reject access. |
| `Memory.reserveLocal_spec` | A new non-null slot is named and addressable, and rejects reads and assignments. |
| `Memory.reserveLocal_preserves` | Reservation leaves every older block unchanged, including tombstones. |
| `Memory.initScalar_spec` | A determinate initializer changes one reserved cell to live, preserves its address and all other blocks, and cannot repeat. |
| `Memory.initScalar_effect`, `Memory.initScalar_uninit`, `Memory.writeScalar_ready` | Vacuous completion makes a scalar live and writable. A read still requires a determinate value. |
| `Memory.localTarget_iff`, `Memory.classTarget_iff` | A bound name selects a complete owner with the same storage coordinate, including the index. |
| `Memory.ClassSlot.coordinate`, `Memory.ClassTransition.other_target` | Distinct checked class roots imply disjoint ordinary fields. A lifetime transition preserves the other destination. |
| `Memory.ClassSlot.leave_reference`, `class_retry_alias` | Leaving a reference-only scope preserves the original slot. Any remaining alias can select it for retry. |
| `Memory.ClassTransition.swap`, `Memory.ClassPath.swap` | A successful order of lifetime edits or finite paths on distinct checked slots can be reversed with exactly the same final store. |
| `Memory.classPath_iff`, `Memory.runClassPath_commute` | The checked path evaluator implements the relation on success. Exchanging independent paths also preserves primitive faults. User code and fault locations are outside this equality. |
| `Memory.classSlot_iff`, `Memory.classTransition_iff` | Destination selection and all five phases agree with the executable checks and pointwise block update. |
| `Memory.ClassTransition.gap`, `.generations`, `.clear_reference` | The lifetime gap retains addresses and rejects access. Reuse advances identities and drops old bindings. |
| `Memory.ClassTransition.retry`, `.publish` | Every permitted retirement allows another reservation. Publication requires construction and preserves all fields. |
| `Memory.active_exits`, `Memory.owed_actions` | Surviving registrations stay in order, including calls due on ended objects. |
| `Memory.registration_spec` | A constructing class becomes live in its original slot, at the head of the cleanup sequence. |
| `Memory.beginDestruction_spec` | A successful destructor entry requires a live object, preserves its storage and rejects re-entry. |
| `completed_iff`, `transfer_spec` | A completed result has a scoped cleanup. Transfer removes that registration and preserves every other block. |
| `exception_transfer`, `outer_handler_retains`, `last_handler_cleanup` | Transfer preserves the live phase and destructor. The last handler schedules that destructor. |
| `intSlot_iff`, `scalarTransition_iff` | Slot recognition and both executable lifetime operations agree with their independent rules, including refusals. |
| `changeScalar_spec`, `changeScalar_gap` | The slot remains allocated. Its old payload is cleared and access is forbidden until initialization. |
| `transparent_replacement`, `generation_succ`, `no_revival` | Successful initialization retains the same address. Bindings and other slots are preserved. A released slot cannot be reused. |
| `scalarTarget_iff`, `selectedTransition_iff`, `selected_success_iff` | Name resolution and selection agree with execution. The selected address must be the address changed by the owner. |
| `Step.place_alias_iff`, `Step.endInt_alias_iff`, `cancelPlacement_selected` | Equal bindings have identical successors. A reference can retry after cancellation without changing the owner. |
| `leave_reference_replacement` | Leaving an inner reference-only scope preserves the outer replacement's live generation, initialized value, original bindings and unrelated storage. |
| `placement_iff`, `placementAbort_iff`, `cancelPlacement_iff` | Starting and cancelling placement agree with the independent rules in both directions. |
| `placement_default`, `Memory.default_replacement`, `Memory.liveScalar_write`, `Memory.default_replacement_alias` | Default placement advances the generation once. An ordinary write through the original binding preserves it. |
| `placement_gap`, `placement_publish`, `placement_unwind` | Evaluation starts in the lifetime gap. A successful store precedes the result pointer. Exceptional cleanup propagates the same exception. |
| `cancelPlacement_spec`, `cancelPlacement_gap`, `cancelPlacement_alias`, `reuse_cancelPlacement`, `cancelPlacement_reuse` | Cancellation preserves the address, retires the attempt and permits retry with a fresh generation. |
| `arrayAddress_extent` | First successful address-of for a non-row complete array installs an extent-one view and preserves its original element extent. |
| `completeExtent_iff`, `unspecifiedEq_iff`, `same_owner_fixed` | The executable predicates match the inductive witnesses for both orientations. The extra choice requires different complete owners. |
| `objectEnd_iff` | The inductive rules for retained and released storage match the executable transition in both directions. |
| `Memory.finish_member_spec` | Every in-bounds cell retains its address and rejects loads and stores, even for a previously initialized prefix. All other blocks are unchanged. |
| `Memory.ended_inaccessible` | An ended record rejects field selection and a second destructor entry. |
| `Memory.finish_owner_released` | Releasing the owner leaves a tombstone at the owner's identity and rejects indirection. |
| `Memory.endRecord_ended` | Retiring a non-null, in-bounds object leaves its block in the ended phase. |
| `Memory.retire_preserves_tombstone` | Recursive retirement preserves all existing tombstones, even for arbitrary graphs. |
| `Memory.mark_preserves_cleanup`, `Memory.promote_spec` | Marking preserves pending cleanup. Named promotion moves the result and the selected temporaries without changing the blocks. |
| `Memory.unmarked_unchanged`, `Memory.marked_owners` | A reference initializer with no marks changes no storage or scope during transfer. Otherwise exactly the marked owners and actions move in order. |
| `Memory.reference_alias` | A successful reference binding leaves all blocks unchanged and lookup recovers the same location. |
| `Memory.load_write` | A successful write of an initialized value can be read back at that location. |
| `Memory.pointer_roundtrip` | After a successful pointer-to-integer conversion, decoding in the same memory recovers the pointer. |
| `Memory.pointer_roundtrip_as` | The same result holds with a compatible target pointee type. |
| `Memory.unspecifiedEq_symm` | The test for unspecified pointer equality is independent of operand order. |
| `Memory.relative_self` | A location compares at equal indices with itself. |
| `Memory.fieldActions_append` | Cleanup of later fields precedes cleanup of earlier fields. |
| `Memory.fieldActions_reference` | A reference member has no owned cleanup action. |
| `Memory.memberActions_last` | The last completed live element is scheduled first, even with an additional pending element. |
| `Memory.memberArray_cleanup` | The member array is scheduled between its later and earlier siblings. Its cleanup uses exactly its completed prefix. |
| `Memory.row_cleanup` | Later rows precede the interrupted row and its completed prefix. Earlier rows follow. |
| `Memory.scalar_before_lifetime` | A pending cell rejects both reads and ordinary writes, independently of its stored value. |
| `Memory.load_initItem` | A completed initializer storing a determinate value makes that value available at its destination. |
| `Memory.finishMemberArray` | A completed embedded array retains its identity, belongs to its parent and leaves all scopes unchanged. |
| `Memory.newException_fresh` | Exception allocation appends a new block and leaves all lexical scopes unchanged. |
| `Memory.baseCast_null` | Any base path preserves a null pointer. |
| `Memory.baseCast_shared` | With the same root, both raw virtual projections agree. The branches can differ in whether conversion is permitted. |
| `supportingRoutes_iff`, `baseRequirements_iff` | The enumerated intermediate paths coincide with the inductive `Supports` and `RequiredBase` relations. |
| `activeBase_iff` | The executable path check succeeds exactly when the projected subobject has an accessible class identity. |
| `BaseConversion.null`, `baseConversion_iff` | Null is preserved. The executable conversion matches the inductive result in both directions, including faults. |

These proofs concern the Lean operations. They assume the caller supplies the
right types, initialization mode and scope boundaries. They do not prove
that Clang translation always satisfies those conditions.
