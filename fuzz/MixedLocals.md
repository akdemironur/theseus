# Integer locals next to automatic owners

This opt-in [development campaign](mixed_locals.py) varies two C++20
callers. An empty `UniqueInt` always returns a null pointer. An empty
`IntList` receives one node before its final emptiness check. The caller
reads a live signed integer as its result and reclaims the full lexical
scope. Both paths use the same scalar introduction, read and cleanup laws.

The [source views generator](SourceViews.md) chooses declaration order,
a distinct unused local, optional checks, direct or short-circuit tests,
values, names and layout. Changing the declaration order changes the
cleanup proof. With the scalar first, the final bulk expiration retires
it. With the object first, the scalar is retired before its destructor.
The initializer range is 1–79 for the handle and 17–95 for the list.
All operands and observations fit signed 32-bit integers. The list assumes
successful allocation. There are no dangling accesses. The initial guard
when present and the final guard must both be false. The disjunction
must evaluate its second operand and the conjunction must skip it.

Each selected draw contributes **two** clients. Every generated case
in this domain is eligible. A case must pass native import and a
read-only check, fixed execution, complete depth-first model search
within 2,000 fuel and one million nodes, and both GCC and Clang at O0
and O2. The prediction comes from the input tuple. The model's dynamic
allocation trace must show an empty boundary and either no allocations
or one matched acquisition and release.

The open proof uses one `cpp_client` with the public
[models](../Theseus/Applications/Mixed/ClassModels.lean), an abstract
realization, the destructor provider, a constructor law and method laws.
The link applies the checked implementation through the
[provider adapter](../Theseus/Applications/Mixed/ClassProviders.lean).
A dependency check requires each operation projection, the lifts,
cleanup, the adapter and the implementation in the appropriate proof.
Revision `64d7dc5` retains the earlier open proof through the two
library-specific signatures. An independent execution witness proves reachability
and the allocation projection for one run. Lean checks the import
barriers, transitive dependencies, axiom inventory and a refutation of
the wrong answer. The first input in each family also checks stale source,
header and translation rejection, then checks the residuals for a changed
answer and a missing contract. The driver replays all five generated
modules with `leanchecker` against the existing imports.

Build the project and run from the root. The first line of a proof run
names its evidence directory. Use the same selection when checking that
directory. `--report` validates the saved run and regenerates its inputs
without repeating proof elaboration.

```bash
python3 -B fuzz/mixed_locals.py --check
export EPHYRA_REPLAY=71026803:0 EPHYRA_SEED=71026817 EPHYRA_TESTS=1
python3 -B fuzz/mixed_locals.py --boundaries
python3 -B fuzz/mixed_locals.py --boundaries --report "$evidence"
```

These settings request one replay, one new draw and two fixed edges,
for eight clients. To isolate one draw use `EPHYRA_REPLAY=71026817:0`
and `EPHYRA_TESTS=0` without `--boundaries`. No run is scheduled.

## Returning with a live object

The `--returns` variation uses the same two provider proofs. With the
object first, the caller returns a final integer literal. With the score
first, the inverted condition takes the early return and reads the
outer score across an empty nested scope. The short-circuit operands
and the abstract answer are unchanged. The audit requires the applicable
rule in the proof term, either `Expression.literalInt` or `WithInt.outer`.
The former requires equality after C++ literal conversion. The latter
checks lexical lookup and obtains the value from the live Iris fragment.
Neither rule changes the inventory. Each path invokes cleanup.

```sh
EPHYRA_REPLAY=71026803:0 EPHYRA_TESTS=0 python3 -B fuzz/mixed_locals.py --returns --boundaries
EPHYRA_REPLAY=71026803:0 EPHYRA_TESTS=0 python3 -B fuzz/mixed_locals.py --returns --boundaries --report "$evidence"
EPHYRA_SEED=84023211 EPHYRA_TESTS=1 python3 -B fuzz/mixed_locals.py --returns
```

Use the first output line from the first command for `evidence`. The
replay and both edges gave six complete cases across six shapes.
The fresh draw gave two more. All eight had direct caller proofs, with
56 audited claims, 28 controls and 32 GCC and Clang observations in total.
The original mode also passed two fresh clients at seed 84023212.

## Checking arbitrary call prefixes

Use `--series` for a list client with detached reads on either side of a
single insertion. The two counts come from the draw. An observer returns
a boolean, the insertion always succeeds under the stated allocation
assumption, and neither discarding nor testing the boolean changes the
list. The final emptiness test must be false. The independent prediction
requires the original matched acquisition and release. The companion
handle client remains in the ordinary mode.

In addition to the usual automatic caller, each list case has a second
open proof via [Class.Cursor.verify](../Theseus/Framework/Automatic/Series.lean).
It works over *any* length of matching source, including multiple mutations.
The proof consumes the actual statements with a checked fold. It derives
the current state and next slot from public operations. It checks lookup,
argument range, every allowed predicate and charge, then destructor space
on the selected return. The user supplies the four public contracts.
No script supplies the method order, receiver identity or intermediate values.

```lean
  cpp_series storage start push test
```

The tactic handles a single default-constructed object, a prefix of
integer-literal mutations or discarded const observations on the same
receiver, then an integer observation or a boolean selecting an early
literal return and a final literal. The declared operation laws remain
responsible for other argument orders and effects within each method.
The general continuation theorem `Class.Cursor.resume` permits a separately
proved suffix and any valid initial cursor. It promises no unbounded
supply of storage.

```sh
EPHYRA_REPLAY=71026803:0 EPHYRA_TESTS=0 python3 -B fuzz/mixed_locals.py --series --boundaries
EPHYRA_REPLAY=71026803:0 EPHYRA_TESTS=0 python3 -B fuzz/mixed_locals.py --series --boundaries --report "$evidence"
EPHYRA_SEED=84023977 EPHYRA_TESTS=1 python3 -B fuzz/mixed_locals.py --series
```

During development the first replay closed both caller goals and failed
the list dependency audit. The draft incorrectly required the plain-table
cleanup theorem in the heterogeneous client. Even with no detached reads,
one insertion and one terminal test reproduced the failure. The checks now
require the mixed cleanup in the ordinary caller and plain cleanup in the
folded proof. Replay with the two edges passed six clients, 45 audited
claims, 16 controls and 24 native observations. The fresh draw passed
both clients with 15 audited claims, 12 controls and eight native results.
There is still just one case per program. The additional proof contributes
no extra first-attempt credit.

### Independent link for the fold

The later series check also derives `foldedVerified` from the full
IntList implementation and the public laws. The dependency audit requires
the fold theorem, actual header link, implementation, laws and adequacy
adapter. It excludes the ordinary caller and its two closed proofs. This
adds one axiom report for each list program. The earlier figures above
precede this extra check.

On the first such run, the four programs passed. Reproducing the report
then detected a formatting change to the generator with `changed mixed
plans`. Restoring the exact recorded generator digest for that report
verified 32 axiom checks, 14 controls and 16 native observations. Keep the
generator unchanged between the two commands, including whitespace.

Replay and a fresh draw at 84025705 passed the same counts using the
final script. Each batch contains two list and two unique-owner cases.
The two list cases have both links. The example below uses the path
printed by the first command as `evidence`.

```sh
export EPHYRA_REPLAY=71026803:0 EPHYRA_SEED=84025705 EPHYRA_TESTS=1
python3 -B fuzz/mixed_locals.py --series
python3 -B fuzz/mixed_locals.py --series --report "$evidence"
```

The same replay with `EPHYRA_TESTS=0` and `--series --boundaries`
checked two replays and four boundary rows. All six shapes passed on the
first attempt, with 48 axiom reports, 16 controls and 24 native observations.
