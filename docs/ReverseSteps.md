# Reversal on a borrowed subrange

The [example](../examples/library/reverse.cpp) reverses the middle three
cells of a five-element array, checks the result, reverses again and
returns a separate local. The [import](../Theseus/Library/Reverse/Program.lean)
and [source equation](../Theseus/Library/Reverse/Instance.lean) connect the
function to a [schema](../Theseus/Library/Reverse/Syntax.lean) parameterized
by declaration identities and source locations. `matches_program` checks
the entire function, including argument and result types. `source_valid`
excludes a method, virtual dispatch, an entry function and colliding
declaration IDs. Clang and translation remain trusted for source correspondence.

## The interval

At a loop head, `i` and `n` delimit a half-open unprocessed interval. The
[loop invariant](../Theseus/Library/Reverse/Invariant.lean) splits the
original list into `left ++ mid ++ right`. Both outside pieces have length
`i`, the middle length is `n - i`, and the current contents are
`right.reverse ++ mid ++ left.reverse`. This applies equally to an
empty range, a singleton and ranges containing duplicate values.

`Invariant.step` proves that an active iteration accesses two distinct
indices in bounds. It exposes the old values for the two loads and
establishes the invariant after two list updates. The variant is
`(n - i) / 2`. It decreases by exactly one per iteration. At zero the
middle has length at most one, so `Invariant.exit` gives the full
reversal. `Invariant.bounds` proves that the left index plus the remaining
variant always equals half the original length, rounded down.

## Machine obligations

* [Expressions](../Theseus/Library/Reverse/Expressions.lean) proves the
  guard under both operand orders of subtraction and comparison. At
  length zero, the subtraction in the guard produces the signed integer
  `-1`. The active branch justifies the decrement and increment with the
  original length bounded by `INT_MAX`.
* [Subscript](../Theseus/Logic/Subscript.lean) evaluates the pointer,
  computes the nonnegative index offset from an arbitrary base and
  designates the address. The scalar block must have no indirection to
  class elements. A live target slot establishes the strict bound.
  [One-past checks](../tests/Subscript.lean) exercise the distinct rules
  for forming a pointer and indexing through it.
* [Local](../Theseus/Library/Reverse/Local.lean) separates reservation,
  name binding, initializer evaluation, initialization and retirement.
  [Steps](../Theseus/Library/Reverse/Steps.lean) combines these facts with
  the two assignments. `exec_body` establishes a complete iteration as
  an `Exec` over arbitrary code and stack continuations.
* [Call](../Theseus/Library/Reverse/Call.lean) starts at invocation when
  argument gathering has recovered the pointer and length. It derives
  the parameter and index slots and the initial loop frame.
  `Frame.step` preserves all pre-existing blocks apart from the buffer,
  where only the cells can change. `Frame.exit` proves fallthrough,
  restores the caller's scopes, preserves its blocks as they were at the
  final loop head and retires all private slots.

The resulting allocation cost is `3 + length / 2`. The three persistent
slots hold the pointer parameter, length parameter and index. Each
iteration reserves one new temporary identity. Even an expired identity
counts against the append-only limit of `2^31` slots. The call requires
a valid range, runtime mode, and room for this complete cost.

These local theorems are inputs to the [Iris contract](../Theseus/Library/Reverse/Contract.lean).
A caller still needs the contract proof for the linked function, the
slice resources, the surrounding continuation and its own allocation
budget. The [empty-call check](../tests/ReverseCall.lean) composes the
machine rules directly for a one-past pointer. It also rules out reusing
the three private identities on return.

## Open proof

[implementation](../Theseus/Library/Reverse/Body.lean) establishes
`Spec p s.fn` for any matching function in a program `p` and valid
source description `s`. The caller supplies the two argument evaluations
in the entry store. [wp_call2](../Theseus/Logic/IndexedLoop.lean)
covers both schedules. The borrowed slice needs a live, initialized
integer in each position, all at the specified generation. Its allocation
can be larger than the range and need not be automatic. For an empty
slice the allocation and a legal pointer are still required.

The machine executes in the real store with the call scopes. At each
loop head, the authority describes the caller's original prefix of the
block array, updated with all writes so far. `Agreement` equates every
entry of that prefix to the corresponding entry in the machine store.
This rules out treating local slots as fresh caller resources on return.
[Exchange](../Theseus/Logic/SliceExchange.lean) frames the second cell
through the first update and applies the second write to the changed
block. `Frame.exit` justifies transporting all remaining tickets to
the actual resumed store. No memory projection is used to run the code.

The proof exposes a normal void return with no events and the reversed
slice under the all-orders WP. The variant bounds source iterations and
temporary consumption. The adequacy claim for a linked program concerns
every finite prefix. It does not assert general machine termination.

## Recheck the local rules

```sh
lake build theseus Theseus.Logic Theseus.Library.Reverse.Instance Theseus.Library.Reverse.Body
.lake/build/bin/theseus import examples/library/reverse.cpp Theseus/Library/Reverse/Program.lean --name Theseus.Library.Reverse.program
lake env lean tests/Subscript.lean
lake env lean tests/ReverseInvariant.lean
lake env lean tests/ReverseSteps.lean
lake env lean tests/ReverseCall.lean
```

## Link a client

The [handwritten proof](../Theseus/Library/Reverse/Client.lean) imports
only [statement rules](../Theseus/Library/Reverse/ClientScript.lean).
It requires the entry equation and an implementation of the open
contract. Each call splits the original storage into prefix, borrow
and suffix and then joins the returned resources. The proof checks the
three intermediate reads, the three restored reads and both adjacent
cells. The unrelated local retains its value 42. At the block exit
[cleanup](../Theseus/Library/Reverse/ClientCleanup.lean) retires every
issued ticket and proves that the resumed live memory has no remaining
objects. The [generated caller](../Theseus/Library/Reverse/ClientGenerated.lean)
uses the same contract on arbitrary positive backing lengths with
an in-bounds return index. It allows an empty borrow and either one or
two calls, reserving space for two.

[Link](../Theseus/Library/Reverse/Link.lean) combines the two proofs with
the source equations. `verified` has a false termination predicate,
`safe` covers every finite reachable prefix, and `only` rules out every
other outcome. [Witness](../Theseus/Library/Reverse/Witness.lean)
checks one run with 400 units of fuel and uses `initial_sound`.
[Results](../Theseus/Library/Reverse/Results.lean) combines the two
directions in `exact_result` and refutes the wrong return contract.
[Controls](../tests/ReverseLink.lean) also reject a changed declaration.
The [dependency checks](../tests/LogicDependencies.lean) enforce the
separation of clients, implementation and execution witnesses.

```sh
lake build Theseus.Library.Reverse.Results Theseus.Library.Reverse.ClientGenerated
lake env lean tests/ReverseLink.lean
```
