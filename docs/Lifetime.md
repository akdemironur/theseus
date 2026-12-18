# Checked lifetimes and nested constructor failure

This page describes the single-root `Lifetime.check` class-table result.
For ordinary `Program` inputs, multiple roots and competing argument
orders, see [core lifetime safety](CoreLifetime.md). Its
[cleanup ledger](Ledger.md) projects to the adoption and entry events
used here.

A failed constructor can leave work at several levels. Suppose `Owner`
has members `A, B` and `B` has members `X, Y`. If `Y` throws after `A`
and `X` have completed, the live obligations are `X, A`. In particular
`B` owns `X` while `B` itself is still under construction. A list of
completed direct children of `Owner` would miss the first destructor.

[The class-table theorem](../Theseus/LifetimeSafety.lean) derives the cleanup
obligations from declarations and real execution steps. It covers a
single-threaded core fragment with one automatic root, recursively owned
record members, throwing constructors, shared writes, calls, handlers
and potentially throwing destructors. The number of fields and depth
are parameters of the input, subject to the machine's storage limit.

## Using the result

```lean
import Theseus.LifetimeBoundary
open Theseus Theseus.Lifetime Theseus.RollbackTrace

def classes : List Class :=
  [{name := "Owner", members := ["A", "B"]},
   {name := "A", members := []},
   {name := "B", members := ["X", "Y"]},
   {name := "X", members := [], effect := {call := true, caught := true}},
   {name := "Y", members := [], fail := true}]

#guard (check classes "Owner").isSome

example {table : List Class} {root : String} {p : Program} {s : State}
    (ok : check table root = some p)
    (path : Reaches p .all (initial p) s) :
    ∃ w, Walk p .all (initial p) w s ∧ LifetimeInvariant p w s :=
  lifetime_safety (check_sound ok) path

example {p : Program} {s : State} {w : List Event} {mode : Policy}
    (ok : Verified p) (path : Walk p mode (initial p) w s) :
    LifetimeInvariant p w s :=
  ok.prefix_safety path
```

`Reaches` forgets observations. The second form keeps the **given**
history, including when the cut falls inside a constructor, a destructor,
its helper or its handler. Both forms quantify over actual transitions
of [Step](../Theseus/Semantics.lean). No checkpoint, fuel, exploration
budget, expected word, concrete slot number or effect proof is an input.

## Previous proof boundary

| Kind of evidence | What was already established | What remained to derive |
| --- | --- | --- |
| General semantics | [Machine](../Theseus/Machine.lean) connects executable steps to `Step`, with a converse for the fixed policy. [Explore](../Theseus/Explore.lean) accounts for all finite outcomes when the search completes. | Neither result supplies an ownership invariant. Unrestricted successors need an argument of their own. |
| Conditional construction and cleanup | [Building](../Theseus/AdoptionTrace.lean) starts with an owner, layout and reserved direct slots. Owned transferred children are leaves, though they can have references. [MemberCleanup](../Theseus/MemberCleanup.lean) connects pending fields to scheduled actions. | Establish the initial slots, progression of the prefix, treatment of a failed child with its own obligations and the untouched suffix. |
| Conditional execution | [Body and Call](../Theseus/RollbackBody.lean) classify real steps and edits with protected slots. [Episode](../Theseus/RollbackEpisode.lean), [execution](../Theseus/RollbackExecution.lean) and [cuts](../Theseus/RollbackCut.lean) prove order, eligibility, consumption or interruption given the appropriate derivations. | Prove the effect discipline and continuation shape from the bodies, including calls and throws. |
| Conditional replacement | [LexicalCleanup](../Theseus/LexicalCleanup.lean) uses an initial owner and classified history. [TreeSeparation](../Theseus/TreeSeparation.lean) and [TreeInvariants](../Theseus/TreeInvariants.lean) reason from nested slots and tree transitions. | Establish the incoming tree and history, and justify frames through user code. |
| Concrete certificates | [Integration](../Theseus/RollbackIntegration.lean) constructs particular witnesses at execution checkpoints. [Bounded.exact](../Theseus/RollbackCheck.lean) and [its applications](../Theseus/RollbackResults.lean) cover the unrestricted paths of four concrete programs using successful bounded certificates. | A declaration-level theorem applicable without computing such a certificate. |
| Empirical validation | The [earlier tests](Rollback.md#trust-and-reproduction) exercise frontend translations, selected observations and native executions. | Correspondence to the language standard and the frontend remains a separate problem. |

The class-table proof reuses `Step`, [Walk, observe and Ticket](../Theseus/RollbackTrace.lean),
memory operations and exception search. It generalizes the obligation
argument separately. It neither assumes nor attempts to construct a
leaf-only `Building` proof for a nonleaf.

## Exact fragment

[Class](../Theseus/LifetimeSyntax.lean) is a typed input grammar for a
core program. [check](../Theseus/LifetimeChecker.lean) takes a finite
list of these declarations and a root class name. It returns the
elaborated `Program` on success. This is a checker for that grammar,
with a soundness proof. Recognizing every equivalent raw AST or checking
arbitrary C++ source is outside its interface.

* A class supplies a string name, ordered member class names, a constructor
  failure bit, a destructor effect and a final escape bit. Each direct field
  is an ordinary by-value record. Its identifier equals its type name.
  Direct siblings must have different names. Different owners can use the
  same class. Fresh classes can represent distinct occurrences with
  different behaviors.
* The table has unique names. The root and every reachable child resolve.
  Reachable member names cannot carry the core's `base:` or `virtual:`
  markers. At every reachable class, `layoutOK` checks the core layout
  operation and one layout slot per field. Traversal of by-value
  dependencies is bounded by the size of the declaration table, rejecting
  cycles. A reused type contributes once per occurrence to storage cost.
  Unreachable declarations need no construction proof.
* There are no explicit arguments. Each method has the implicit `this`
  pointer. A constructor initializes its members in order and then either
  returns or unconditionally throws the integer 1. Any node can throw
  after its own members. Failure at any child interrupts its parent's
  list at that point. For a particular table the first encountered throw
  is fixed. Conditional input-dependent failures and throws between
  arbitrary statements are outside the grammar.
* An [effect](../Theseus/LifetimeEffects.lean) is a block containing, in
  order, an optional assignment of a core integer literal to `g`, an
  optional call of `write()` assigning 1, and an optional local
  `try { throw 1; } catch (...) { g = 2; }`. Each omitted operation is
  a skip. After that block the destructor either returns or throws 1.
  Methods are potentially throwing. An escaping destructor is allowed only
  if some reachable constructor has a throwing body. The syntactic
  `hasThrow` test need not predict which body throws first. Its proof
  rules out the inductive declaration property `Returns` for the root.
  A successful root construction would imply `Returns`. Consequently
  every reachable final destructor throw occurs during propagation.
* Main initializes a shared integer to zero, declares one automatic root
  inside a block under a catch-all and falls through to return zero.
  There is no module initialization. The core resolves `g` through its
  scope stack. This models access to a shared scalar. Literal C++ methods
  cannot look up a caller's local by name. A source realization would
  need an accessible global or explicit reference plumbing. Similarly,
  the grammar uses core identifiers and integer literals without checking
  C++ spelling, lookup or literal typing.
* For a node with children of costs `c₁ … cₙ`, set
  `cost = n + 5 + Σ cᵢ`. Require `3 + cost(root) ≤ 2^31`. This
  conservative size check comes from the LP64 block-token guard in
  [Memory.reserve](../Theseus/Memory.lean). Initially the null slot,
  scalar and root account for three slots. The proof charges each
  constructor its direct reservations, receiver and room for exception
  handling. It reserves three more slots per pending destructor through
  `bill(m,q) = m.blocks.size + 3 · length(q)`. Tombstones still count
  toward the frontier. The check includes skipped subtrees. It places
  no limit on the number of machine steps taken by the proof.

`check_sound` establishes `Verified p` by static lookup, layout and
mutual tree/list induction. The latter predicate is a declarative
sufficient condition on the actual program and may hold more broadly
than the executable grammar. It mentions no trace or state. The proof
of `Verified.safe` works directly from this condition.

## Why combine induction, simulation and contracts?

A single inductive well-formedness predicate over the entire instruction
stack would have to recover the suspended initializer, parent slots and
earlier obligations at each reduction. A separate evaluator for
construction and exception search would duplicate subtle control rules.
A body frame alone would leave the order and timing of control transfers
unproved. The implementation divides the work as follows.

1. **Constructor contracts.** [Request and Cursor](../Theseus/LifetimeBuild.lean)
   quantify over a construction site, arbitrary older obligations and
   continuations for success and failure. They describe the slot, caller
   scopes, waiting queue, fresh storage and room to allocate. The cursor
   splits the fields into a completed prefix and a reserved suffix.
   [Launch](../Theseus/LifetimeLaunch.lean) proves that the real
   construction rule creates this initial cursor. [Child selection](../Theseus/LifetimeChild.lean)
   and [transfer](../Theseus/LifetimeAdopt.lean) discharge the obligations
   for the next field. [Mutual induction](../Theseus/LifetimeSafety.lean)
   follows class containment and lists of fields. [Main](../Theseus/LifetimeMain.lean)
   and [the initial-state proof](../Theseus/LifetimeInitial.lean)
   close the contracts from `initial p`.
2. **Abstract obligations over real steps.** [Safe](../Theseus/LifetimeCommon.lean)
   is a finite derivation from a state to a terminal outcome, indexed by
   a construction/cleanup flag and a stack of debts. Each transition
   supplies an actual fixed-policy step and evidence ruling out other
   successors. The inductive proof constructs this derivation from
   declarations. No derivation is supplied to the checker. A separate
   [History](../Theseus/LifetimeResults.lean) accounts for the prefix
   already executed. `LifetimeInvariant` joins it to the remaining
   derivation at the same queue, or records the terminal escape.
   `Verified.initial_invariant` and `LifetimeInvariant.step` prove
   initialization and preservation, then `walk` lifts preservation to
   any finite prefix. This invariant contains progress information as
   well as safety.
3. **Effects.** The block language gives a small syntactic discipline.
   `effects_run` derives the frame at every intermediate state by actual
   steps, including binding a call, changing scopes, allocating an
   exception and executing the handler. Every previously present block
   except the shared scalar is unchanged. The scalar remains writable,
   the record graph is preserved and the original scopes are recovered
   at return. [Destructor execution](../Theseus/LifetimeDestructor.lean)
   handles the phase change and receiver separately. Multiple bodies
   can write the same scalar. No claim is made about commutativity.
4. **All policies.** [Single.fixed](../Theseus/LifetimeOrder.lean)
   eliminates the extra unrestricted rules at each supported instruction.
   Argument permutations of empty lists collapse. The effect statements
   introduce no reversible expression region or competing scheduling
   choices. Fixed determinism therefore identifies each actual successor.
   The theorem covers `.all` and `.fixed`, with no genuine branching
   within this grammar. The [core proof rules](../Theseus/CoreRules.lean)
   separately check every permitted successor at a fork.

## What the invariant says

### Storage and phases

At every reachable live state, `LifetimeInvariant.heap` yields
[Heap](../Theseus/LifetimeGraph.lean). Every record occupies one
non-null, generation-zero block without array or deferred-element
metadata. At most one record has automatic storage. Each member has an
earlier parent, a stored offset and an actual non-reference field binding
in that parent. Each owned field points to a later member with the
corresponding position. `Heap.root` recovers a present automatic owner
of any record. Strict increase along field edges gives well-founded
[recursive release](../Theseus/LifetimeRelease.lean), even for records
whose constructors never started. These are properties of record slots.
They do not establish byte-level ABI layout or arbitrary pointer validity.

[Instruction theorems](../Theseus/LifetimeBoundary.lean) expose the
phase and transfer facts without assuming that an observer reported an
event.

* `construction` takes a reserved destination to constructing, preserving
  storage kind, position and generation. `registration` starts with a
  constructing block. A completed member temporarily has a lexical exit
  until the next `initField`. The automatic root keeps its lexical action.
* `transfer` locates the constructing parent, field binding, live child
  and receiver scope. The scope loses its exit and the child's block gains
  the matching destructor. The new ticket is eligible. This is the point
  when the child joins its parent's obligations.
* `dispatch` identifies the head of the waiting list in the actual store.
  The step changes its live block to destroying and preserves the rest
  of the list. The ticket carries the address, generation and destructor
  name. An eligible member must still have that name installed. For the
  root, the lexical action supplies the name.
* `retirement` accepts a constructing or destroying record. A member
  becomes ended and loses its destructor. Releasing the automatic root
  leaves no record in the store. `exit` gives the same absence at the
  empty instruction stack. The terminal abort carries no memory and
  implies no further reclamation.

### Order, interruption and nested failure

A [debt](../Theseus/LifetimeProtocol.lean) stores the entire expected
live block, address and destructor. `Pending m q` requires pairwise
distinct block numbers, valid debts and exact contents in `m`.
The list concerns transferred children and a registered root. A live
member between registration and transfer still has a lexical obligation.

Let `M` be the list of member adoptions in chronological order. During
construction the pending list is `reverse M`. At the start of cleanup
freeze this list and let `R` be the singleton published root on success
or the empty list on failure. At every subsequent cut,
[CleanupOrder](../Theseus/LifetimeResults.lean) gives

```text
entered ++ waiting = R ++ reverse M
observed word      = map adopted (tickets M) ++ map entered (tickets entered)
```

The concatenation has distinct block numbers. `LifetimeInvariant.live`
recovers the waiting list and its full store facts even during a helper
call. Once a destructor has entered, it is no longer waiting. The
observation records entry, independently of whether the body returns.

The inductive step behind these equations is
[Forest.push](../Theseus/LifetimeForest.lean). When a child completes,
the queue becomes `child :: (itsChildren ++ older)`. Its own member
actions are postponed until after its user body. `Matches` recomputes
the actual field actions in **any** store satisfying the corresponding
pending assertions. [Forest.drain](../Theseus/LifetimeDrain.lean)
first dispatches the child, then drains its descendants and retires it
before continuing with older siblings. The frame for the older siblings
is derived through that whole traversal.

When a child fails, [Cursor.unwind](../Theseus/LifetimeFailure.lean)
first drains the child's completed prefix with the original propagation
suspended. Its failure continuation starts at the child's `endObject`.
[failed_child](../Theseus/LifetimeProgress.lean) retires it and derives
that its ended slot and the reserved later slots issue no actions. The
parent can now unwind its earlier children. If that continuation is cut
off by termination there is no resumption. No constructor above the
failure gets published by this path.

`LifetimeInvariant.failure` starts at an actual constructor throw. It
recovers the queue from the preceding adoptions, proves each debt
eligible, excludes every non-live slot (in particular the failed node
and its constructing ancestors), and produces `Safe p true q` at the
propagation step. `Safe.cleanup` then forces the remaining event word
to be just entries in queue order, with an initial segment permitted on
termination. This also applies at cuts during cleanup.

### Outcomes and termination

* **Safety** holds for every finite prefix. In particular no unobserved
  `destroy` or `initField` can bypass the order theorem.
* **Partial correctness** follows from `Verified.rollback` or
  `Safe.trace`. A regular final state returns 0 with the queue exhausted.
  Main catches the original exception, so successful construction and
  successful rollback can have the same return value. An escaping
  destructor throw during unwinding gives
  `terminated "exception escaped cleanup during unwinding"`. Its entry
  is counted. The entry list can be the entire expected list if the last
  body throws. `LifetimeInvariant.escape` forces this terminal state in
  the throwing step. `termination` recovers a destroying receiver,
  throwing method and escape path from a step reaching that state.
  `check_normal` proves normal exit and complete consumption for tables
  with every escape bit false, even with local catches during unwinding.
* **Termination of execution** is separate from the modeled termination
  outcome. `Verified.terminates` proves accessibility under the reversed
  step relation, excluding infinite executions. `Safe.finish` exhibits a
  complete execution under either policy. `Safe.extend` extends each
  finite prefix and `Safe.unique` equates complete words and outcomes
  across policies. Thus neither a lack of final runs nor a search limit
  makes the conditional result vacuous.

## Applications

[The examples](../Theseus/LifetimeExamples.lean) use one family of
checked tables. In the first two rows only `Y` throws during construction.
`X` assigns 7, calls the helper and catches a local throw before its
optional final throw. `A` writes 40 if reached.

| Program | Adopted members | Destructor entries | Outcome |
| --- | --- | --- | --- |
| `Y` fails | A, X | X, A | normal 0 |
| `Y` fails and `X` escapes | A, X | X | termination |
| Owner body fails | A, X, Y, B | B, Y, X, A | normal 0 |
| All constructors return | A, X, Y, B | Owner, B, Y, X, A | normal 0 |

`witness` computes one word per case with a kernel-checked bound.
`exact` uses the general uniqueness theorem to exclude every alternative.
`every_prefix` and `incomplete` apply also to interrupted histories.
`registrations` and `dispatches` constrain the actual instructions at
every reachable state in the first two cases. Only A and X can even
reach registration. On the escaping path only X can reach dispatch.
[Deterministic tests](../tests/lifetime.lean) check the writes, rejected
tables, reused types and deeper failure with skipped siblings. The test
and witness bounds occur only in applications.

## Replacement and the remaining boundary

The class-table theorem uses fresh storage with generation zero. The
[replacement extension](../Theseus/LifetimeReplacement.lean) composes
the effect proof with the existing [lexical history](../Theseus/LexicalCleanup.lean)
rules. It is **conditional**. It requires an incoming owner and history,
a step context with an accessible earlier scalar and room for an
exception, and a nested slot for the tree results.

* `effects_history` derives the disjoint lexical steps for a preexisting
  protected slot. `effects_retained` preserves the current generation and
  retained scope exit. `Preserves.cut` and `Preserves.tree_cut` cover
  interruptions inside the block, including the nested member actions.
* `effects_gap` starts with a history ending in retirement and a
  single-action scope. After the effect block an unrepaired gap forces
  the model's destruction-outside-lifetime UB diagnostic.
* `effects_retry` extends that history through a real retry reservation.
  The root generation becomes its original generation plus the previous
  reservation count plus one. Each descendant advances by one, is
  reserved and loses its old destructor. The member actions are empty
  and the lexical scope survives. The proof stops before argument
  evaluation.

The [core program proof](CoreLifetime.md) derives its ledger from the
initial state. [Repeated attempts](../Theseus/RepairChoice.lean) cover
rethrows during argument evaluation, constructor failure and publication
under competing orders. The [translated examples](FixtureProofs.md)
combine multiple roots, nested rollback and access through a saved
pointer after repair.

The two results still leave arbitrary user calls, bases, arrays,
delegating constructors, general exception specifications and reentrant
lifetime changes outside their common scope. The audit concerns
the Lean model with shared memory and control primitives. It does not
certify frontend translation, compiler behavior, general resource leak
freedom or the correctness of the model against ISO C++.

## Language and research context

The interpretation follows the [N4861 clause analysis](Rollback.md#language-argument-and-fragment)
for [member initialization](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13),
[exceptional cleanup](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3),
[destructor sequencing](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
and [termination](https://timsong-cpp.github.io/cppwp/n4861/except.terminate#1.4).
An escaping source destructor here would need a potentially throwing
exception specification such as `noexcept(false)`. These clause links
motivate the rules. The formal conclusions quantify over Theseus.

* [Ramananandro, Dos Reis and Leroy, POPL 2012](https://gallium.inria.fr/~tramanan/cxx/construction/2012popl.pdf)
  mechanize a continuation and store invariant in Coq. Their Lemma 6 and
  Corollary 7 track phase progress and uniqueness. Theorem 13 gives a
  conditional pairwise order result, and Theorem 16 gives exact matching
  at the allocating block's exit. Their model treats inheritance and
  virtual dispatch. Section 8 discusses exceptional cleanup and placement
  as extensions. Here the suspended propagation and the possibility of a
  terminal prefix are central.
* [Norrish, A Formal Semantics for C++, §5.6.4](https://trustworthy.systems/publications/nicta_full_text/1203.pdf#page=71)
  describes storing completed subobjects at two stack depths for normal
  and exceptional cleanup. The explicit receiver exit and the transfer
  to a parent's member slot play related roles here.
* [Monteiro, Gadelha and Cordeiro, Model Checking C++ Programs](https://onlinelibrary.wiley.com/doi/10.1002/stvr.1793)
  encode bounded C++ behavior including exception-handler matching in
  SMT. In Theseus bounded execution supplies application witnesses. The
  proof over class declarations establishes the general result.
* [Mommen and Jacobs, Verifying C++ Dynamic Binding](https://arxiv.org/abs/2306.02073)
  use separation logic with subobject dispatch information for modular
  reasoning about polymorphic destruction. Our frame argument is local to
  the selected effects and ordinary record containment.

Run `scripts/check.sh` for the build, [dependency audit](../tests/Audit.lean)
and deterministic regressions. To run the table tests separately after
building, use `lake env lean tests/lifetime.lean`.
