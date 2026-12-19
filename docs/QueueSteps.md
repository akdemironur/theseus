# Symbolic execution of queue.hpp

The method proofs in `Theseus.Library.Queue.Calls` accept any executable
with a proof of `Header.Linked library p`. The five equations in
`Queue.Syntax` identify the record, constructor and three functions by
checking complete definitions against the imported header. `Queue.Links`
provides separate proofs for the two imported callers.

## Receiver and arguments

`Queue.Public` names the class, the calls, the automatic object and the
borrowed address. `Queue.Layout` tracks a fresh automatic root and four
member blocks with generation zero. The field offsets in the machine's
LP64 layout are 0, 8, 12 and 16 bytes, with a 24-byte root. The borrowed
block precedes the root. The output reference may designate a later
object or a disjoint cell in the earlier allocation. The caller must own
the output separately from the slice. The method proof never assumes a
particular starting index in the borrowed block.

`Library.Method.enter` starts at an actual invocation with any operand
order satisfying `gather`. It requires ordinary dispatch outside active
construction or destruction of this receiver, runtime evaluation and
space below the machine's allocation limit. A value argument consumes a
private block. A reference names an existing address checked by
`Memory.element`. All three methods allocate the receiver pointer.
`Method.put_body` commutes changes to older live cells with the method
frame. `Method.leave` expires precisely the private parameter blocks.

## Method effects

The following table describes the machine transitions provided to the
resource proofs. Each theorem holds for an arbitrary continuation and
remaining operand stack. Expired blocks remain in the machine store as
`none`, so the size of the store can increase on a failed operation.

| Theorem | Changed old cells | Result | Expired blocks |
| --- | --- | --- | --- |
| `size` | none | logical length | 1 |
| `push_full` | none | false | 2 |
| `push_success` | circular tail and count | true | 2 |
| `pop_empty` | none, including the output | false | 1 |
| `pop_success` | output, head and count | true | 1 |

The success rules require the corresponding slot of a live int array.
The caller supplies that slot from its slice and the
[representation relation](Circular.md). For a pop, `Represents.front`
identifies the value in the head slot with the first element. The bound
of 2³⁰ on positive capacity justifies the signed operations preceding
remainder. `Ready.pushed` and `Ready.popped` reestablish the field layout
and values for the buffer transitions. Failure proofs cover the early
return and its two nested scope exits.

These are implementation-level rules. The checks in
`tests/QueueCalls.lean` instantiate them at capacity one in both callers.
They check argument permutations, an unchanged failed push, wrap to
head zero and output preservation across retirement.

Run these checks from the repository root.

```sh
lake build Theseus.Library.Queue.Calls Theseus.Library.Queue.Links Theseus.Library.Queue.Automatic
lake env lean tests/Method.lean
lake env lean tests/QueueLayout.lean
lake env lean tests/QueueCalls.lean
```

## Hiding the circular buffer

The [representation](../Theseus/Library/Queue/Representation.lean)
ties the logical list to a physical list of exactly the specified
capacity. It owns the entire borrowed slice, including unused cells,
and the separate storage and value permissions for the object and
members. `representation.disjoint` rejects any overlap between borrows,
even at an unused cell. A distinct output reference may share a block
with the borrowed range if it is outside that range. The proof derives
the four field values from Iris agreement at every call.

[Mutation](../Theseus/Library/Queue/Mutation.lean) accounts for the
permissions consumed and returned by each machine write. Push updates
one borrowed cell and the count. Pop updates the caller's output, the
head and the count. `Changes` transports the allocation shape and
composes the changes with the retirement of method parameters.
[Methods](../Theseus/Library/Queue/Methods.lean) proves `push_spec`,
`pop_spec` and `size_spec` from the header link, for the same concrete
view. The unchanged branches have an empty write set and preserve
the whole borrow. No client proof or executable entry occurs in these
derivations. [QueueMethods](../tests/QueueMethods.lean) applies each
result at both links and rejects the shared-spare-cell case.

```sh
lake build Theseus.Library.Queue.Methods Theseus.Library.Queue.Links
lake env lean tests/QueueMethods.lean
```

## Automatic construction

`Queue.Fresh.exec` executes a declaration from `f.before` to `f.after n`.
Its premises supply the imported constructor result type, a range of
length `n`, space for eight more blocks, and two expression evaluations
that leave the reserved destination unchanged. `Initializer.two` covers
both argument orders before constructor dispatch.

The fresh root is named at reservation. The machine computes the record
layout and reserves all four fields. `Fresh.init_body` starts each member
lifetime in order. The completed call expires the receiver, pointer and
length arguments before registering destruction. `Fresh.constructed`
gives the public memory effect, `Fresh.after_range` preserves the borrowed
subrange and `Fresh.ready` supplies the initialized fields. The storage
proof imposes no condition on prior cell contents. The FIFO contract
separately requires the full live slice, positive capacity and the signed
arithmetic bound.

```sh
lake build Theseus.Library.Queue.Constructor Theseus.Library.Queue.Links
lake env lean tests/QueueConstructor.lean
```

## Destruction

`Layout.destroy` starts at the implicit destructor instruction generated
by the enclosing scope's cleanup plan. The record enters the destroying
phase. The count, head, capacity and data pointer end their lifetimes in
that order. Ending a scalar member keeps its block until the final
`endObject` retires the complete object. The `Destroyed` result accounts
for exactly five retired blocks and preserves every other block, including
all cells of the original allocation. A subsequent lexical scope exit
retains responsibility for other automatic objects.

```sh
lake build Theseus.Library.Queue.Constructor Theseus.Library.Queue.Destruction
lake env lean tests/QueueDestruction.lean
```
