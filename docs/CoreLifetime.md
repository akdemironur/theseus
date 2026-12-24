# Lifetime safety for ordinary Theseus programs

A single accepted program can have multiple live trees, two different
constructor orders, failed nested construction and repeated replacement.
For example, in [retry.cpp](../tests/fixtures/lifetime/retry.cpp) one order
destroys a newly constructed Marker during rollback. The other keeps
that Marker until the end of the block. At the fork we must allow both.

[CoreSafety.lean](../Theseus/CoreSafety.lean) proves the following in
`Theseus.CoreLife` with `Theseus.Ledger` open and `{p : Program}` implicit.

```lean
theorem lifetime_safety (accepted : Accepted p) :
    Declarative p ∧
    (∀ {w s}, Walk p .all (initial p) w s → SafeCut p w s) ∧
    (∀ f, ¬Reaches p .all (initial p) (.final (.fault f))) ∧
    Acc (fun t s => Step p .all s t) (initial p) ∧
    (∃ w o, Walk p .all (initial p) w (.final o) ∧ Permitted o)
```

[CoreLifetime.lean](../Theseus/CoreLifetime.lean) strengthens that result.
For every supplied prefix, `lifetime_guarantees` identifies one book for
the current state, all legal successors, the history of each lexical
slot and cleanup order over every subsequent interval. A separate
conclusion gives an actual first step and a path to a permitted outcome.
The [six-milestone audit](LifetimeAudit.md) records checks on the
hypotheses and dependencies of these proofs.

The [exact signatures](LifetimeSignatures.md) include the instruction,
family and fixture theorems. The [ledger guide](Ledger.md) describes
the observed events. The [fixture guide](FixtureProofs.md) explains the
frontend boundary, exact outcome equivalences and C++20 clauses.
The earlier [single-root proof](Lifetime.md) remains available.

## What acceptance requires

[Accepted](../Theseus/CoreCheck.lean) takes an ordinary `Program`. It
requires the syntax screen and a derivation of the local verification
conditions starting at `⟨initial p, Ledger.empty⟩`. No initial owner,
choice policy, claimed result or cleanup history is supplied.

1. [CoreProfile](../Theseus/CoreProfile.lean) checks declarations, member
   IDs, receiver and parameter shapes, effect targets, constructor
   spellings and a conservative gap analysis. [CoreGrammar](../Theseus/CoreGrammar.lean)
   derives an inductive statement judgment for every function. The
   judgments track the environment and the outstanding gap on fallthrough.
2. [CoreRules](../Theseus/CoreRules.lean) checks assertions about the
   current control stack, operand stack, memory and ledger. A region
   supplies an `Assertion` built from the empty set, labels indexed by
   natural numbers, union and rank shifts. A label gives a rank and
   a family `Nat → Point`. The validator checks every point in that
   family, including every element of its one-instruction successor list.
   The site and edit checks must pass, the ledger update must succeed,
   and the next point must meet the exit assertion or have a smaller rank.
   An open region may stop at its interface. A closed one has exit
   assertion `False`. A label can cover arbitrarily many configurations.
   The family is a Lean function, so admission still requires a proof of
   the local conditions for every index. The checker accepts no predicate
   about paths or results as a label.
3. `To.thenRegion` composes interfaces. `Region.fork` combines alternative
   assertions by disjunction and takes a common upper rank. Neither rule
   needs a common final state. `mem_outgoing` proves that using the
   existing successor generator at the actual instruction arity covers
   exactly the legal steps. [Straight.step](../Theseus/CoreStraight.lean)
   is available only after proving that this list is a singleton.

[CoreValidator](../Theseus/CoreValidator.lean) supplies proof-producing
tactics. For example, these are the two patterns exercised in
[CoreExamples](../Theseus/CoreExamples.lean).

```lean
import Theseus.CoreExamples
open Theseus.CoreLife Theseus.CoreLife.Examples Theseus.CoreLife.Validator

set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

example : Accepted direct := by validate_lifetime

example : Accepted forked := by
  validate_lifetime
  lifetime_fork
  all_goals lifetime_block
```

`validate_lifetime` checks syntax and reduces a basic block.
`lifetime_fork` produces an obligation for each alternative. A remaining
goal requires a proof, possibly by induction on syntax and composition
with another open region. Tactic failure alone proves no rejection.
Admission is proof-producing and conservative. There is no decision
procedure here for arbitrary C++ programs. The CLI still explores the
machine independently of Lean admission.

## What is true at a cut

`Ledger.Walk` attaches observations to real transitions. It erases to
`Reaches` and to the previous `RollbackTrace.Walk` projection.
`Accepted.reachable` recovers a labelled path from plain reachability.
`SafeCut p w s` supplies a book for the **given** past and endpoint and
an updated invariant for every legal next step. It also gives the
one-step storage frame and layout relation. This applies within argument
evaluation, method bodies, cleanup, suspended propagation and handlers.

* `Closed.stable` forgets the rank. `initialization`, `preservation` and
  `prefix_safety` use only these unranked local rules. The invariant
  contains the result of replaying the past, the currently valid store
  and obligations, and their order, generation and accounting facts.
  It contains no future execution or assertion about the safety of
  later runs.
* `Closed.terminates` uses strict descent separately to derive
  accessibility for the unrestricted step relation. Machine progress
  then gives `Accepted.extend` from any prefix. `Accepted.outcomes`
  permits an integer return with every issued lifetime consumed exactly
  once, or modeled termination with reason
  `exception escaped cleanup during unwinding`. Termination of execution
  holds in both cases. Neither UB nor unsupported operations are possible
  on accepted paths. The modeled termination outcome can interrupt cleanup.

`Accepted.guarantees` uses `Invariant.unique_book` to relate the prefix
and interval results. `Guarantees` is a theorem conclusion. Its
quantification over continuations appears neither in the validator
nor in the inductive invariant.

## Storage, effects and replacement

[OwnedForest](../Theseus/OwnedForest.lean) follows non-reference fields
in both directions. A member has one parent and field, including its
offset. Block indices strictly increase down a path. Every tracked
block has a root and two distinct roots cannot own the same block.
A borrow reaches a live external automatic integer. Two roots can write
the same integer, so reversing their calls can change the answer.

[OwnedFrame](../Theseus/OwnedFrame.lean) compares tracked blocks and
their lexical registrations in both directions. At most one tree can
change in a transition. `Frame.disjoint` identifies that tree from a
changed slot. [OwnedLists](../Theseus/OwnedLists.lean) lifts this to
arbitrary inventories and subpaths, including fresh allocation and
release. `Accepted.fold_frames` derives the list of actual changes.
It retains every field, value and scheduled action for unmodified owners.
There is no root-count parameter.

[CoreRegistration](../Theseus/CoreRegistration.lean) recovers the actual
pending register instruction. Success creates a fresh lexical root or a
temporary member action. `Accepted.transfer` consumes that precise
temporary action at field initialization. Propagation skips the failed
parent and schedules its owned children in reverse field order.
[OwnedRoster](../Theseus/OwnedRoster.lean) identifies the saved member
list of a live root with exactly its record descendants. All proper
descendants are live in the root generation. `Accepted.dispatch` recovers
actual named destructor entry, its prior live phase, ticket, order and
uniqueness. `Invariant.previously_issued` requires earlier adoption,
registration or publication for each entry.

[Accepted.repaired_exit](../Theseus/CoreExit.lean) starts with a reachable
explicit destruction instruction, its step and any normal continuation.
It recovers the selected address and the unchanged lexical position.
The later automatic entry is at the head of the queue. Its generation is
strictly newer and equals the old generation plus **all** intervening
reservations at that address. A real publication of that generation
occurs in the interval. No classification of intervening attempts is
required. [LedgerProtocol](../Theseus/LedgerProtocol.lean) also recovers
the generation-zero registration, the sequence of repairs up to the
explicit call, and every later attempt up to lexical dispatch. See
`Accepted.explicit_protocol` and `Protocol.retry`.
[LedgerSafety](../Theseus/LedgerSafety.lean) treats reservation,
constructor entry, nested rollback, retirement and publication separately.

[Accepted.saved](../Theseus/CoreAccess.lean) takes an earlier ordinary
field path to an integer, the actual intervening path and a commit step.
[Layout](../Theseus/OwnedLayout.lean) preserves by-value field IDs,
addresses, offsets and types across edits. Released blocks remain
tombstones. After commit, selection by the old field IDs and dereference
of the saved address reach the same live slot. A numeric cell loads its
current value. Publication preserves the bindings then in scope. The
generic theorem does not assume that an arbitrary variable holding a
pointer was never reassigned. The translated examples prove the actual
saved binding, alias, value and conversion, including the repaired path.
`Roster.gap_member` and `Reservation.gap` distinguish the earlier gap.

## Admission boundaries and counterexamples

| Restriction | Reason |
| --- | --- |
| A single runtime program, integer main, ordinary records with named destructor functions, by-value records, integers and integer reference fields | The ownership relation models disjoint ordinary subobjects. Bases, unions, overlapping fields, arrays, virtual dispatch and general overlays need other layout rules. |
| Distinct declaration IDs and field IDs, receiver-first methods with integer or integer-reference arguments, restricted expressions and one integer or catch-all handler per try | These are the environment, conversion and handler forms proved here. Two fields may have the same class. Constructor lookup strips the brace marker for signature matching only. Execution retains argument spelling and exception specifications. |
| Receiver-based compound writes through integer references, local integer post-increment and assignment of a literal to a non-reference integer, selected comparisons, address operations and conversions | These suffice for noncommuting effects and saved accesses. The syntax tests alone cannot rule out overflow, stale storage or bad receiver values. The instruction obligations cover those cases. |
| One selected gap name per syntactic control path, matching type, restricted placement arguments, local scalar resets, matching branch joins | This rules out many ambiguous alias and control flows. A handler starts with the incoming gap. Actual exception search and the machine's checked complete-object selection still have to verify. |
| One provisional member ticket and one active cleanup stack, exact saved members per live root | This excludes some constructor-local lifetimes interleaved with an unfinished enclosing tree. It supports the two-root examples and nested handlers below. |
| Single-cell tracked blocks, empty or singleton sparse maps in frame comparisons, machine layout and allocation checks | The model uses signed 32-bit integers, block numbers below 2^31 and allocation sizes below 2^32. A reachable resource or range fault prevents admission. The natural-number generation count is independent of allocation count. |

The two stages serve different purposes. In [CoreExamples](../Theseus/CoreExamples.lean),
a member selected through a reference passes the syntax tests but fails
the complete-object check. Incrementing the largest signed integer also
passes syntax and reaches a fault. Reading a field during the gap gives
an actual lifetime diagnostic. Removal of the read permits reconstruction.

[Examples.other_order](../Theseus/CoreRejection.lean) has a successful
fixed run and passes the syntax screen. With parentheses one legal order
passes 1 to the first parameter and executes an overflowing increment.
The real fault witness rules out acceptance. Braces force the first
parameter to receive 0 and the validator accepts the program.

A second distinction is easy to miss. Consider a class with one
nontrivial member. In a handwritten core term, a constructor that skips
the initializer can leave the member reserved when the root registers.
If it initializes the member and then declares another record locally,
a single unpartitioned stack can instead associate that member with the
local when it registers. In each case the bare forest and ledger can
both pass at the bad cut. [Examples.wrong_rosters](../Theseus/CoreRejection.lean)
proves normal model executions and failure of admission for both cases,
and admission for the simple complete initializer. The second rejection
limits the verifier. It implies no C++ UB.
[Ownership tests](../tests/owned.lean) also mutate generations, offsets,
borrows, lifetime lists and shared effects.

## Applications and trust

* [Repair](../Theseus/RepairAttempts.lean) uses a list of syntax choices
  for parenthesized or braced placement attempts. The argument rethrows
  a currently handled exception. A nearer handler catches it. This
  consumes a generation without allocating another exception each time.
  Induction proves admission and the exact history for every finite
  list, including two consecutive failures before success.
* [Repair.Choice](../Theseus/RepairChoice.lean) follows any such list
  with two competing increments. Either the constructor succeeds or it
  throws and the handler repairs the object. The last generations are
  the length plus one or two. These open families use a flat class.
  The [translated programs](FixtureProofs.md) exercise nested failures
  under the same theorem.
* [Repair.Join](../Theseus/RepairJoin.lean) lets the increment compete
  with the rethrow on **every** parenthesized attempt. The catch sees
  0 or 1, then resets the counter. `Straight.join` proves that both arms
  reach the next statement with the same ledger projection. This rule
  requires neither uniqueness of the path nor equality of intermediate
  states. The proof checks the suffix once by induction on syntax.
  `repeated_choices` realizes every selection of orders, enforces left
  first with braces and gives the exact final histories for both outcomes.
* [OwnedExample](../Theseus/OwnedExample.lean) builds an earlier Pair
  and fails a later Pair in an inner scope. Its two Leaf fields have
  distinct IDs. Their destructors throw and catch locally, even during
  rollback. An arbitrary list of reads in the handler selects surviving
  fields. The earlier tree and its registration are preserved. The
  sequence of calls is right then left, followed by the earlier Pair
  and its right and left children. `outer_frame_at` covers every cut in
  the rollback interval. `local_catches` witnesses both throws of 8,
  their catches and the original suspended exception with value 7.

The C++20 interpretation follows the [memory notes](Memory.md) and
[fixture clauses](FixtureProofs.md#c20-interpretation). Member order
follows [N4861 class.base.init/13](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13).
The placement boundary uses the clarification in
[CWG 2721](https://cplusplus.github.io/CWG/issues/2721.html). Reservation
precedes the new initializer. The model keeps the original lexical action
and applies same-type transparent replacement recursively to corresponding
ordinary subobjects after successful repair. These are interpretation
choices. The results concern the modeled profile, including its restrictions
on storage and effects.

Lean checks the proofs, including tactic-generated reflexivity proofs.
The general theorem uses no exploration bound, proposed trace or outcome.
The bounded reductions in closed applications check all outgoing edges
for admission and separately check exact predictions and witnesses.
The kernel and the repository's existing allowed logical axioms are
trusted. The C++ correspondence additionally relies on Clang, the JSON
frontend, the printed core syntax and ID normalization. There is no proof
of frontend correctness or general C++ conformance here.

From the repository root run

```sh
lake build theseus Theseus
scripts/check.sh
for f in tests/fixtures/lifetime/*.cpp; do echo "$f"; .lake/build/bin/theseus --all "$f"; done
```

The standard check includes the axiom and dependency audits, ownership
and witness tests, repeated translation, definitional equality against
the imported terms, and model-only CLI checks. Keep `gap.cpp`
model-only.
