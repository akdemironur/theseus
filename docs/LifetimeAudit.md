# Review of the six lifetime milestones

The [integrated result](../Theseus/CoreLifetime.lean)
is `Theseus.CoreLife.lifetime_guarantees`. See [the Lean signatures](LifetimeSignatures.md)
for its exact type and [the profile](CoreLifetime.md) for the restrictions on
admission. The interpreter and the earlier lifetime theorems are unchanged.

## 1. What must a program supply?

The original local obligations were sound, but the certificate could
name an arbitrary proposition about a point and a rank. That interface
made it hard to tell whether a certificate depended on future safety.
[CoreRules](../Theseus/CoreRules.lean) now represents assertions by
positive sets of current points. A label supplies a natural-number rank
and a function from indices to configurations. A proof must cover
**every** index. Unions support forks and rank shifts support sequential
composition. The closed interface fixes the only exit assertion to false.

The other input to `Accepted` is the Boolean syntax screen on the actual
`Program`. `screen_declarative` gives the statement, scope, handler and
gap judgments. The screen alone is insufficient. For example, a placement
through a reference to a member passes it, then fails the complete-object
check. `Examples.member_target` proves both facts. The checker also permits
a handler to reset a separate non-reference integer to a literal. The
[negative checks](../tests/LifetimeChecks.lean) exclude a reference
target, a variable RHS and an out-of-range literal.

The result is a proof-producing validator. Label selection can involve
human guidance and arbitrary Lean functions. The kernel checks the
local obligations regardless of how the labels were chosen. This does
not establish a complete decision procedure or a full C++ type system.

## 2. What survives an arbitrary interval?

`Owned.Forest.root`, `unique_field`, `separated` and `borrowed` distinguish
ownership edges from shared references. The parent block index strictly
decreases on the way to a root. `Owned.anchor_root` uses the actual block
array size to justify this traversal. `Accepted.fold_frames` derives a
list of changed owners from the path. `Owned.Preserved` retains the
blocks, field contents and scheduled actions for every untouched owner.
The external scalar may change.

The prior equations for a segment of adoptions or a segment of cleanup
require a classification of that segment. [LedgerCleanup](../Theseus/LedgerCleanup.lean)
proves the relative order across **arbitrary** intervening events.
`Accepted.cleanup_order` compares the obligations at the cut with
entries already consumed and the remaining queue. `Accepted.normal_cleanup`
eliminates that queue on normal return. Separate orders for automatic
slots and for each tree allow explicit destruction of an older object.
`Accepted.registration`, `transfer`, `failed_constructor` and `release`
cover temporary registration, transfer, propagation and storage release.
These results have no parameter limiting the number or depth of trees.

## 3. Can a skipped alternative be hidden?

`Local` uses the actual arity of the current instruction. `mem_outgoing`
proves both directions of the correspondence with `Step p .all`.
`Closed.stable` erases ranks. `initialization`, `preservation` and
`prefix_safety` then induct forward on the supplied observed path.
`Closed.terminates` separately derives accessibility by rank descent.
`Accepted.nonempty` exhibits a real first step and a permitted completion.
`Accepted.extend` works from every prefix.

[Examples.other_order](../Theseus/CoreRejection.lean) is a counterexample
to inferring admission from the default run. In `X(i++,i++)` with
`i = 0`, the constructor increments an integer already at its maximum
only when its first argument is nonzero. The default order returns 0.
The other legal order reaches a modeled overflow. The parenthesized input
is rejected and its braced counterpart is accepted. On the positive side,
`Fixture.retry_fork` and `admitted_choices` exhibit two reachable
schedules with different cleanup histories and different normal results.

## 4. Where do generations and earlier declarations come from?

[LedgerProtocol](../Theseus/LedgerProtocol.lean) recovers the registration
of each outstanding root in generation zero and the actual intervening
events for that slot. Its backwards induction follows both sides of every
edit of the root list. Its forwards induction follows that same slot to
automatic entry on a given normal path. `Protocol.retry` distinguishes
retirement before constructor entry, retirement after entry and successful
publication. All consume one generation. `Protocol.count` counts the
reservations in the projection. `Accepted.repaired_exit` also gives
the count on the unfiltered interval, the latest publication and the
head of the actual queue. Duplicate entry of an address and generation
contradicts `Invariant.unique`.

`Accepted.explicit_protocol` starts at the destruction instruction
with a path from `initial p`. It needs no owner, declaration, generation,
number of attempts or classification of the suffix from the caller.
A normal suffix is necessary for the eventual automatic call. The
escaping fixture shows why. `Accepted.saved` takes a prior ordinary
field route and a real commit, then derives the corresponding route,
dereference and current integer load for an initialized numeric cell.
It does not assume that an arbitrary pointer variable is immutable.
The [fixture proofs](FixtureProofs.md) check the actual alias, pointer
binding and conversion independently. `Reservation.gap` and
`Roster.gap_member` cover the period before publication.

## 5. Are the four C++ cases proved on the translated inputs?

[The import check](../scripts/fixtures.py) repeats translation, compares
ID-renamed terms, compares the generated file and asks Lean to prove
that each imported constant equals the full fresh term after renaming.
In the review runs all four raw translations differed across processes.
All four matched after renaming. The trust boundary includes Clang, the
JSON frontend, printed core syntax and declaration ID renaming.

`retry_verified`, `ordered_verified` and `escape_verified` instantiate
the general theorem. [FixtureLifetime](../Theseus/FixtureLifetime.lean)
additionally recovers the actual two-root cut at the address computation
and applies the interval results. The three `_before_throw` lemmas
recover the tag 4 stored at adoption and the subsequent throw of 7
on the same failed branch, independently of later destructor output.
Each input has an equivalence for its full observed words, its ledger
projection and its final outcomes. The [fixture table](FixtureProofs.md#what-the-proofs-distinguish)
gives the results. `gap_rejected` uses syntax. `gap_unsafe` independently
uses a reachable lifetime diagnostic. Gap was checked only in Theseus.

## 6. Which proofs scale beyond closed examples?

[Repair.Join](../Theseus/RepairJoin.lean) admits every finite list of
parenthesized and braced failed attempts. On each parenthesized attempt
the increment and rethrow can occur in either order. At the handler the
increment has either happened or been skipped. A reset joins both arms
at the next statement. `joins` inducts on the list with the generation
and remaining program open. It reuses one proof for the suffix.
`schedules` constructs a path for every selection of orders, with a
different generation at each measurement. The final constructor has two
outcomes, one requiring a further repair. `exact` excludes other histories.
The rethrow uses an existing exception, so extending the list does not
exhaust the allocation budget. This family uses a flat class. Nested
member failure is exercised in the translated inputs.

[OwnedExample](../Theseus/OwnedExample.lean) independently admits every
list of handler reads of two same-typed fields. The previous endpoint
comparison alone could not rule out a temporary change. `outer_frame_at`
checks every intermediate cut. `local_catches` exhibits two distinct
exceptions with value 8, the throwing and catching steps in the two
destructors, and the original exception with value 7 still suspended.
In both applications the fixed declarations determine the relative
allocation offsets. The symbolic derivations check those states against
the machine from its initial state. Batching adjacent singleton checks
in the ownership example is an elaboration optimization. Every batch
requires every individual successor and snapshot check, and the rule
for a single instruction remains available.

## Audit boundary and reproduction

[The dependency test](../tests/LifetimeDependencies.lean) traverses the
kernel environment, including constructor types and the values of
theorems and private helpers. It separates the acceptance definition,
invariant, interval results, general proofs, symbolic applications and
a closed positive control. It checks for specific dependencies such as
`run`, `traverse`, `explore`, `Steps`, `RollbackTrace.record`,
`Single.fixed`, the old `Lifetime.Safe`, `ground` and fixture constants.
The interval theorem also excludes the segment classification lemmas.
The test detects dependencies on these implementations. Inspection of
the induction and local rules is still needed to rule out a new,
differently named enumeration. The closed control must use both the
bounded checker and the general theorem. Deliberately including that
fixture proof among the general results caused the test to fail.

The [closed checker](../Theseus/CoreGround.lean), the fixture prediction
certificates and the closed rejection examples use bounded computation.
A cutoff cannot certify universal coverage. A fault on a single witnessed
path suffices to refute admission. The general proofs use neither fixture
addresses nor an execution budget. Lean's reduction settings affect proof
construction. They are absent from the theorem hypotheses.

Run `lake build` and `scripts/check.sh` from the repository root. The
[progress record](LifetimeProgress.md) includes the final commands and
counts. The [axiom audit](../tests/Audit.lean) retains the existing
allowlist of `propext`, `Classical.choice` and `Quot.sound`. The Lean
kernel and the stated model remain trusted. No assertion of general
C++ conformance follows from these checks.

### Replaying the compiled declarations

The review also ran the installed Lean kernel on the complete import
graph of `tests/Audit.lean` in an empty environment. Replay passed for all
180 imported project modules and their dependencies. To reproduce it
after building, use a temporary directory for the target module.

```sh
audit_dir=$(mktemp -d)
mkdir -p "$audit_dir/tests"
lake env lean -o "$audit_dir/tests/Audit.olean" tests/Audit.lean
LEAN_PATH="$audit_dir" LEAN_NUM_THREADS=2 lake env leanchecker --fresh -v tests.Audit
```

Targeting `tests.Audit` restricts replay to its imports. This uses Lean’s
kernel and leaves the external frontend outside the replay check.
