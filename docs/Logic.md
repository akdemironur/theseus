# Verifying C++20 programs with Iris-Lean

Start with the [checked tutorial](LogicTutorial.md). The public module is
[`Theseus.Logic`](../Theseus/Logic.lean). It exports the proof rules
without importing fixture programs, linked applications or witnesses.
The tutorial imports its translation separately. For exact types see
[the Lean signatures](LogicSignatures.md). The ordinary interpreter
entry point remains [`Theseus`](../Theseus.lean).

The design follows [VST](https://vst.cs.princeton.edu/) in giving
source-level reasoning rules a soundness argument against the operational
semantics. Like [BRiCk](https://skylabsai.github.io/BRiCk/), the design
separates translation from compositional reasoning about C++ constructs
in Iris. The semantic endpoint here is the existing Theseus small-step
model for C++20 on x86-64 Linux. There is no compiler correctness claim.

## Results

Each row has a closed proof for every finite prefix, plus independent
execution witnesses. Each `VerifiedMain` uses `fun _ => False` for allowed
termination reasons. Each exact result is an equivalence for `OutcomeOf`.

| Program | Open client | Closed proof | Exact normal results |
|---|---|---|---|
| [reference.cpp](../examples/reference.cpp) | [reference_client](../Theseus/Logic/Reference.lean) | [reference_verified](../Theseus/Logic/ReferenceLink.lean) | [82](../Theseus/Logic/Results.lean) |
| [bump_many.cpp](../tests/fixtures/logic/bump_many.cpp) | [many_spec and many_client](../Theseus/Logic/LoopClient.lean) | [bumpMany_verified](../Theseus/Logic/LoopLink.lean) | [42](../Theseus/Logic/Results.lean) |
| [bump_many_prefix.cpp](../tests/fixtures/logic/bump_many_prefix.cpp) | [same two theorems](../Theseus/Logic/LoopClient.lean) | [bumpManyPrefix_verified](../Theseus/Logic/LoopLink.lean) | [42](../Theseus/Logic/Results.lean) |
| [restore.cpp](../tests/fixtures/logic/restore.cpp) | [restore_client](../Theseus/Logic/RestoreClient.lean) | [restore_verified](../Theseus/Logic/RestoreVerified.lean) | [79 or 83](../Theseus/Logic/RestoreResults.lean) |
| [counter.cpp](../tests/fixtures/logic/counter.cpp) | [advance_client](../Theseus/Logic/CounterClient.lean) and [main_client](../Theseus/Logic/CounterMain.lean) | [counter_verified](../Theseus/Logic/CounterLink.lean) | [42](../Theseus/Logic/Results.lean) |
| [penalty.cpp](../Theseus/Trial/penalty.cpp) | [Trial.caller](../Theseus/Trial/Client.lean) | `Trial.verified` | [27](../Theseus/Trial/Witness.lean) |
| [meter.cpp](../Theseus/Trial/Tariff/meter.cpp) | [Trial.Tariff.caller](../Theseus/Trial/Tariff/Client.lean) | `Trial.Tariff.verified` | [72](../Theseus/Trial/Tariff/Witness.lean) |
| [dial.cpp](../Theseus/Trial/Dial/dial.cpp) | [Trial.Dial.caller](../Theseus/Trial/Dial/Client.lean) | `Trial.Dial.verified` | [15](../Theseus/Trial/Dial/Witness.lean) |

## Exact safety theorem

In namespace `Theseus.Logic`, with `Iris` and `Iris.BI` open, the
[definition and theorem](../Theseus/Logic/WP.lean) have the following types.

```lean
def VerifiedMain (p : Program) (Q : Int → Prop) (T : String → Prop) : Prop :=
  ∀ γ, initialWorld γ (initial p) ⊢ wp p (initial p) [] (results Q T)

theorem adequacy {p : Program} {Q : Int → Prop} {T : String → Prop}
    (h : VerifiedMain p Q T) (s : State) (path : Reaches p .all (initial p) s) :
    match s with
    | .live .. => ∃ t, Step p .all s t
    | .final (.normal n) => Q n
    | .final (.terminated r) => T r
    | .final (.fault _) => False
```

There are no other hypotheses. To use an application theorem, apply
`adequacy reference_verified s path`, for example. The live case follows
from machine progress. The final case needs the Iris proof. A caught
exception remains a live control transfer. Modeled termination is a
separate final outcome. Both modeled undefined behavior and unsupported
operations are faults. The theorem states safety and partial correctness.
A witness establishes that a result is possible. Neither statement
requires termination of every execution.

### Why it covers every order

The index of `wp` is an actual `State` and a word of
[`RollbackTrace`](../Theseus/RollbackTrace.lean) events. A live state
contains the full instruction continuation, operand stack and `Memory`.
There is no erasure or reconstruction of those components. The
contractive functional `pre` uses a basic update. At a live state it
requires a successor and, for **every** `Step p .all s t`, the later
of the same WP with `observe s t` appended. A final state requires the
postcondition on the word and outcome. A program state, including one
inside cleanup, is never implicitly switched to a deterministic policy.

The optional [one-instruction interface](../Theseus/CoreRules.lean)
has the two-way theorem
`CoreLife.mem_outgoing : t ∈ outgoing p s ↔ Step p .all s t`.
It uses the actual choice arity at that instruction. [Segment.next](../Theseus/Logic/Segment.lean)
requires all successors to reach the specified open continuation with
the same observation word. Rules can also produce distinct continuations
by applying `wp_next` or using [Branches](../Theseus/Logic/Branches.lean).
A supplied reachability proof acquires observations by `observed`.
`RollbackTrace.Walk.reaches` removes them again.

`wp_walk` inducts on the supplied finite observed path, obtaining a
finite number of later modalities. `closed_post` allocates the initial
ghost map by `allocate`, specializes the universally quantified proof
and uses Iris update elimination, later soundness and pure soundness.
No execution budget is chosen in the verification. For a missing main
the actual initial state is already a fault. Its initial world is
allocatable, so this cannot be discharged vacuously.

## What a client owns

[Inventory.lean](../Theseus/Logic/Inventory.lean) uses an authoritative
Iris map with keys `(block, index + 1)` for elements and `(block, 0)` for
allocation permissions. The [scalar rules](../Theseus/Logic/Heap.lean)
restrict this same map to single-element integer blocks.
A name `γ` identifies one map. `world γ m` owns its authority and a
`Models m` fact for every issued entry. `point γ a g n` owns the exclusive
fragment and requires index zero. The entry records the generation,
type, phase and stored value. A change of generation keeps the same key.
Authority and fragment together give a live initialized one-cell int,
its physical block, generation, successful load and modifiability
under runtime evaluation. Arithmetic bounds use the separate `Fits`
predicate. The model can leave unrelated or reserved blocks unissued.

* `exclusive` rules out two owners even with different claimed values
  or generations. A reference parameter aliases the address without
  allocating a second cell or permission.
* `fresh_point` needs physical freshness. `write_point` updates authority
  and fragment together. `write_frame` preserves any disjoint assertion.
  `end_point` consumes the fragment on retirement. `stale` and
  `wrong_generation` reject a tombstone or mismatched generation.
* The exact-state WP holds the entire memory as a semantic index.
  The spatial interpretation is used at [triple](../Theseus/Logic/Hoare.lean)
  and [action](../Theseus/Logic/Action.lean) boundaries. A multi-step
  rule must prove every intervening machine step and justify the
  corresponding resource transfer at its boundary. There is no claim
  that the issued map mirrors every transient storage edit.
* A class view or guard obligation adds physical facts about the root,
  fields and lexical action. [Counter](LogicCounter.md) owns the field
  permission. The view provides an addressable location.
  The representation supplies the exact header and generation, and the
  method proofs extract these from the representation. [Restore](LogicRestore.md) owns the saved member separately
  from the external cell.

## Composing calls and exits

`ExprWP` and `StmtWP` quantify over the surrounding control and operand
stacks. `Call` concerns a real invocation with a live continuation. Its
postcondition receives an exit, the resulting memory and the events
added by the call. `resume` distinguishes fallthrough, an expression
value, a pending return and a propagating exception. A final state
retains only the outcome, so resource transfer happens before that
state. [Composition](../Theseus/Logic/Composition.lean) proves the
sequence and return rules, including the one-step correspondence for
skipping pending code during unwinding.

`Triple.use` supplies the continuation, `Triple.consequence` adjusts
preconditions and postconditions and `Triple.frame` retains a resource
on every exit. `Call.handle` makes both call exits explicit. The
[linking proof](../Theseus/Logic/Linking.lean) discharges a finite
environment in order. A new body can use earlier proofs. To see the
actual discharges, inspect [the loop link](../Theseus/Logic/LoopLink.lean),
[the guard link](../Theseus/Logic/RestoreVerified.lean) and
[the class link](../Theseus/Logic/CounterLink.lean).

For a sequence of unary calls, [Source.Resume](../Theseus/Logic/Caller.lean)
retains the referent, generation, ghost map and a user-selected frame.
`init_world` uses the machine's `Memory.initScalar_effect` to show that
the result variable was reserved, so initializing it preserves the
issued cells. `Resume.call` uses `Memory.reserveLocal_preserves` before
reapplying a contract. `Resume.finish` opens the frame and `Reads.kept`
uses its agreement proof for a direct return. The [dial caller](../Theseus/Trial/Dial/Client.lean)
uses this sequence twice on one location.

## Scope of the interface

The [tutorial](LogicTutorial.md) specifies the supported scalar and
branch shapes. [The counted loop](LogicLoop.md) has a symbolic iteration
count and a user-supplied invariant. The general expression, action and
exit rules also support proofs with more detailed syntax and layout
evidence. The specialized restore and counter main lemmas check the
particular translations, including their scopes and allocation layouts.
Moving those clients to a different layout can require new evidence.
The proof mode is interactive. The [library examples](LibraryVerification.md)
extend the scalar interface with indexed storage, dynamic allocation,
a move-only owner, linked lists and scoped concurrency. General placement
replacement and verification of arbitrary C++ remain outside the interface.

See [the input boundary](LogicFixtures.md), [the independent trials](LogicTrial.md)
and [the audit](LogicAudit.md) for commands, trust assumptions and checks.

## Indexed storage

Use `open Theseus.Logic.Indexed` with the public import. The [slot
rules](../Theseus/Logic/Indexed.lean) use the same authority as the
scalar predicates. `of_scalar` and `of_point` move a proof to this
interpretation. The [examples](../tests/Indexed.lean) show how a write
initializes the second element and frames the first. They also refute a
second token for the same address, even with a different type.

* `Slot` connects a typed fragment to a non-null in-bounds location,
  generation, effective phase (including a partially initialized
  array), sparse contents and runtime memory. `Shape` checks the value
  constructor. A source operation must also establish integer bounds,
  conversions, pointer provenance and permission to modify the object.
* `owner` is an exclusive ticket for the allocation's storage kind,
  type and size. Cell writes leave it unchanged. `Slot.frame` only needs
  distinct addresses. The [lifetime rules](../Theseus/Logic/IndexedLifetime.lean)
  use the machine's complete automatic integer slot check before reuse.
  `replace` proves the reservation, initialization and generation change.
  It rejects the old fragment even when both values coincide.
* [Rule](../Theseus/Logic/IndexedRules.lean) uses the existing `wp`,
  quantifying over a frame, history, postcondition and continuation.
  `Expression.read` requires a determinate value. `Expression.assign`
  takes a live destination, including one with indeterminate contents,
  and returns the destination glvalue. These rules assume read-only
  expression evaluation for their operands. Their machine derivations
  cover all modeled orders through `Eval` and `Segment`.

## Contiguous integer borrows

[Slice](../Theseus/Logic/Slice.lean) represents the list starting at the
supplied address. `slice.split xs ys` and `slice.join xs ys` move the
boundary by `xs.length`. Given `xs[i]? = some x`, `slice.focus` exposes
the ith integer and a linear continuation which accepts any replacement
and gives the updated list. `slice.update` also changes the physical
store. `slice.disjoint` excludes an overlap at any pair of valid indices.

The empty predicate owns no cells. Pass `Range m a n` separately for
pointer arithmetic. This requires non-null storage even for zero length
and permits a range starting at the one-past pointer. `Range.one_past`
justifies computing the end. `past_end` exhibits the fault for a load
at the end of the allocation. A shorter subrange can end at a live
neighbor which requires its own permission.

[Array ownership](../Theseus/Logic/ArrayOwnership.lean) separates the
storage ticket from the borrow. `fresh_array` requires a fresh block,
all its slot facts and preservation of earlier blocks. `retire_array`
takes the entire list and the owner and requires evidence of physical
retirement. Neither update on its own proves that a C++ function executed
a deletion. The [regression](../tests/Slice.lean) issues two cells,
checks recombination and rejects a one-cell overlap.

The [reverse interface](../Theseus/Library/Reverse/Contract.lean) specifies
a borrowed subrange and two pure arguments. Each call needs space for
two parameters, the left index and one temporary slot per swapped pair.
Its postcondition records the exact growth and retirement of all these
slots together with the reversed borrow.

The [spatial loop rule](../Theseus/Logic/IndexedLoop.lean) lets the
invariant relate a natural variant, a machine store and an Iris assertion.
It can quantify over a changing list and its representation. At a
positive rank the proof must cover a body execution and re-establish
the invariant at the preceding rank. At zero it must justify the
remaining continuation. Both cases use the guard on the current store.
The [reverse proof](ReverseSteps.md) uses this rule with two operand
orders for the call and an arbitrary caller frame.

## Methods with abstract state

[Indexed.View](../Theseus/Logic/IndexedMethod.lean) packages a stable
receiver address, a structural predicate on the live store, and an Iris
predicate over any Lean state type. A method specifies its logical state
before and after, its return value, any extra resources transferred
through arguments, a storage budget, and the blocks where it may write.
`Method.nullary` and `Method.unary` combine receiver and argument
evaluations with the contract at invocation. `Apply.use` delivers the
actual resumed memory and the independent caller frame. They require
a continuation with ordinary dispatch, outside construction and
destruction of the receiver. The argument expressions in these two rules
have to leave memory unchanged.

[Changes](../Theseus/Logic/Changes.lean) records preserved scopes,
unchanged block metadata, the possible writes and the precise number
of retired slots. It composes across calls and transports range facts.
A read-only method can have a nonzero cost and an empty write set.

[Queue.Contract](../Theseus/Library/Queue/Contract.lean) uses `List Int`
as the state. The output reference carries a separate live ticket, so it
may share the backing allocation only outside the borrowed range.
Construction uses eight slots. Each push consumes two slots, and each
pop or size call consumes one. Full and empty failures preserve every
old block. A pop preserves the output cell on failure. The independent
[framing lemmas](../Theseus/Library/Queue/Frame.lean) apply the abstract
contract with a second queue in the frame, including when both queues
borrow from one allocation. These results take the method specifications
as premises. Their [controls](../tests/QueueContract.lean) need no
private field definitions.

The [linked FIFO](QueueSteps.md) discharges these premises for both
included clients. [Batch.issue and Batch.retire](../Theseus/Logic/Batch.lean)
also expose the finite-family ownership transfer used to account for
the object and its four fields. New keys must be distinct and absent
from the initial interpretation. Collection must justify preservation
of every fact outside the retired keys.

## Move-only ownership

Import `Theseus.Library.Unique.Apply` and `Theseus.Library.Unique.Move`
for the contracts used by the [two](../examples/library/unique_a.cpp)
[callers](../examples/library/unique_b.cpp) of
[UniqueInt](../examples/library/unique_int.hpp). The physical class
layout is absent from those imports. Each contract takes a program and a
view. A linked header supplies the body proofs in
[Methods](../Theseus/Library/Unique/Methods.lean) and
[MoveMethods](../Theseus/Library/Unique/MoveMethods.lean).

A holding is empty or identifies an allocated integer and its value.
`V.valid` describes the live storage. `V.own` supplies the exclusive
handle and the separate asset for its optional target. A borrow returns
the integer permission with a wand to reconstruct ownership, including
after a write. It leaves the free permission inside the wand.
`Get` uses only the handle. `Release` returns the old pointer and transfers
the asset to the caller, leaving a valid empty handle.

| Operation | Effect | New machine slots |
| --- | --- | ---: |
| Get | Preserve the handle and its target | 1 |
| Release | Transfer the asset without freeing it | 2 |
| Reset | Free the old target if present and take the supplied asset | 2 |
| Assign from a distinct owner | Free the old destination target, take the source asset and empty the source | 5 |
| Assign from self | Preserve the original owner and return its reference | 1 |

The slot costs include the synthetic receiver and nested calls. Each
slot is absent on return, but the append-only store retains its index.
The client must also budget for argument evaluation. For example,
`Reset.fresh` needs three slots and proves the same result for either
order of evaluating the receiver and allocating the integer. It uses
the successful scalar allocation semantics. The reset contract requires
a separate asset even when the argument has the same pointer value as
the old target. [UniqueMethods.lean](../tests/UniqueMethods.lean)
refutes that precondition for a non-null alias.

The [execution witnesses](../Theseus/Library/Unique/Witness.lean) check
42 for the move constructor client and 20 for the caught exception.
They also check ordered acquisition and release with an empty inventory
before the final transition. These are independent reachability checks.

### Scope exit and exactly-once disposal

[Destroy.leave](../Theseus/Library/Unique/Leave.lean) handles a lexical
scope containing any finite stack of these owners. The caller supplies
all owners in reverse declaration order and a slot for each receiver.
The proof computes the real cleanup order from `Memory.actions`. The same
suffix rule permits a return or a pending exception. Each destructor
records one entry. [Cleared.empty](../Theseus/Library/Unique/Cleanup.lean)
uses coverage of the live store to conclude there are no live blocks.
An exception in flight can instead be kept outside the footprint with
`Cleared.other`.

[Flow.trans](../Theseus/Library/Unique/Flow.lean) concatenates the lists
of physical integer identities disposed of by successive calls.
[Post.flow and Destroyed.flow](../Theseus/Library/Unique/Account.lean)
derive those lists from the written footprint and the proved post-state,
including the case of no disposal. The lists have no duplicates.
For an object present at the start of any such suffix, `Flow.exactly_once`
proves a count of one when it is no longer live at the end.
`Flow.still_owned` rules out disposal while the same object remains live.
[The controls](../tests/UniqueCleanup.lean) check that release followed
by destruction leaves the transferred object live and that a second
retirement of the same allocation contradicts the physical facts.

### Move construction client

[Spec](../Theseus/Library/Unique/Spec.lean) collects the three constructors
and six usage and cleanup rules. [Implementation](../Theseus/Library/Unique/Implementation.lean)
fills the record for any program linked to the header.
[Declare](../Theseus/Library/Unique/Declare.lean) and
[Readopt](../Theseus/Library/Unique/Readopt.lean) start with a C++ local
declaration. The root is reserved first. A constructor argument can allocate
or release storage before the member exists. The slot costs including the
root are three for default construction, five for adoption from scalar
new, five for move construction, and six for adoption from release.

[Caller.first](../Theseus/Library/Unique/First.lean) proves the first
client for every representable initializer. It uses 14 additional slots
including both observations and final destruction. The caller invokes
the supplied return continuation with a live store satisfying
`Caller.reclaimed`. The [public script](../Theseus/Library/Unique/Client.lean)
specializes this proof to 42. [ClientEntry](../Theseus/Library/Unique/ClientEntry.lean)
checks the source terms, including locations, against the two generated
programs. [Link](../Theseus/Library/Unique/Link.lean) derives `verifiedA`
and `safeA` independently of execution. Only [Results](../Theseus/Library/Unique/Results.lean)
needs the witness to derive the reverse implication of `exactA`.

[Caller.moves](../Theseus/Library/Unique/First.lean) generalizes that
client to any number `n` of empty checks with `n + 14 ≤ 2^31`. That
bound includes the initially reserved null slot, the two constructions,
all checks, the read and both destructors. The inductive proof keeps the
moved-to integer framed while the moved-from owner is observed.

[Caller.second](../Theseus/Library/Unique/Second.lean) is the exceptional
case. For distinct names and any representable `x`, `y` and `z`, the
first assignment moves `x` into the empty destination. The second
disposes `x` and takes `y`. Self-move preserves `y`. After release into
the third owner, the second owner acquires and resets `z`. Throwing the
observed `y` unwinds all three owners. [Catch](../Theseus/Library/Catch.lean)
keeps the exception's storage and value tickets separate from the
handler parameter. [Unwind](../Theseus/Library/Unique/Unwind.lean)
proves only the exception survives the owners and no allocation survives
the catch. The initial guard and the entire trace use 42 block slots.

The second source [client](../examples/library/unique_b.cpp) chooses
10, 20 and 22. `completeB` supplies the live return guarantee,
`verifiedB` and `safeB` cover all finite prefixes and `exactB` adds a
separate execution witness for 20. [UniqueLink](../tests/UniqueLink.lean)
rejects the result 10 and excludes 22. The [recorded disposal
words](../Theseus/Library/Unique/Witness.lean) describe reachable fixed
runs. The universal reasoning uses the source rules, coverage of all
live slots and the absence of slot reuse. It assumes successful scalar
allocation and the current target limits, with no allocator exhaustion
exception.

## Owning lists

The [IntList header](../examples/library/int_list.hpp) has one owning
head pointer. A [node](../Theseus/Library/IntList/Model.lean) has both a
root identity and an integer payload. [Reach](../Theseus/Library/IntList/Reach.lean)
relates the ordered chain to loads of its next members, ending at null.
[Representation](../Theseus/Library/IntList/Representation.lean) separates
each node and its two member blocks from the receiver and the tail.
Finite reachability and separation rule out cycles, including between
nodes that happen to store equal values.

[Construct, Invoke and Destroy](../Theseus/Library/IntList/Contract.lean)
are supplied together by [implementation](../Theseus/Library/IntList/Implementation.lean)
for a linked program. Callers quantify over the view. Each [action](../Theseus/Library/IntList/Action.lean)
updates a list of nodes. Projecting out the values commutes with the
sequence update. A pop needs a live integer outside the list footprint.
It returns false and preserves the integer on empty. Push requires a
representable value and successful allocation.

| Operation | Additional block slots at length n | Result |
| --- | ---: | --- |
| Declaration | 3 | Empty owner |
| Empty test | 1 | Whether n is zero |
| Push | 8 | Fresh head followed by the original chain |
| Pop | 1 empty, 2 otherwise | Tail and output, retiring exactly the old head on success |
| Reverse | n + 2 | The reversed sequence of node identities |
| Clear | n + 1 | No nodes, receiver reusable |
| Destructor | n + 2 | All reachable nodes and the owner retired |

The costs include receiver, argument and loop slots. [Trace.run](../Theseus/Library/IntList/Trace.lean)
accepts an arbitrary legal finite call sequence fitting the remaining
block budget and a frame. The continuation gets the replies, the output
after every pop, and a [history](../Theseus/Library/IntList/Accounting.lean)
relating the initial and final stores. The history accounts for every
surviving block and the exact cost. Destruction retires the remaining
footprint.

The [two-list client](../examples/library/list.cpp) checks an empty pop,
pushes into both lists, reverses the first and returns from a successful
pop. The [open proof](../Theseus/Library/IntList/Client.lean) permits
two extra clear calls followed by reuse, and an optional second reversal.
The larger family fits a 60-slot bound. The [link](../Theseus/Library/IntList/Link.lean)
derives live reclamation, `verified` and `safe` for 42. [Results](../Theseus/Library/IntList/Results.lean)
pairs this with a separate witness, rejects 20 and 9 and rules out
using the node's data member as the output. [ListLink](../tests/ListLink.lean)
also excludes the two early failure codes.
