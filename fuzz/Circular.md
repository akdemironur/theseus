# Using the upstream circular buffer

The public contracts for the selected specialization live in `Theseus.Library.Ring.API`.
They include the range borrow, the iterator lifetime, both insertion overloads, endpoints,
queries, removal, overwrite on full and destruction. `Recover` restores liveness from the
attachment and a valid backing range when an unrelated temporary expires. The current
provider is the existing implementation linked to the pinned v0.7.0 header.

Import the translation and `Theseus.Applications.CircularMode`. For example,
`Theseus.Applications.CircularWindow` uses this open statement.

```lean
import Theseus.Applications.CircularMode
import Theseus.Library.Ring.Window

namespace Demo
open Theseus Theseus.Logic Theseus.Library.Ring

theorem observed {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} (entry : initial p = initial window)
    (ops : API p V A I L) (recover : Recover V A) :
    VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

end Demo
```

The iterator client supplies one more checked interface premise,
`isMethod p unequalName = true`. The link discharges it by reduction. The two
entry theorems are open in the provider. In `CircularLink`, `windowAPI` and
`weightedAPI` establish their contracts using the same implementation and two
independent `Header.Linked` proofs. `CircularResults` adds existence from independent
witnesses. The compatibility test `tests/framework/CircularOpen.lean` checks the older
statement forms including universal quantification over the source file name.

## Supported shapes

`Framework.Dialogue.Read` and `Do` pass the abstract post-state, exact allocation cost,
resource frame and observed event sequence into the continuation of an operation.
`Run` describes the unverified statement suffix. It requires the actual memory to
agree with the live context and budget and quantifies over the incoming history.
Successful disjunctions retain the left operand's effects. Comparisons against pure
literals require both operand orders and rule out alternative decompositions with
explicit premises. A method returning a reference supplies a loan that must be
returned before the next operation.

The circular adapter handles an automatic zero-initialized int array, a span
constructed from its pointer pair, literal pushes with materialized temporary
arguments, pop and query guards with a skipped failure branch, direct observations
and one saved integer result. Two additional loop rules handle an inclusive ascending
counted insertion and a weighted iterator traversal over arbitrary logical contents.
The traversal checks signed products, additions and increments. Two independently
owned scalar registers may survive repeated traversals. The registered shapes fix
the arithmetic recurrence. Other iteration schemes or observations require new
proved rules. The induction is on remaining insertions or the remaining suffix.
Every visit accounts for creation and retirement of the end temporary and both
evaluation orders of the product. These are finite-prefix safety results with a
separate existence witness.

## Reproduction

Run from the repository root after building Theseus. Check the exact header bytes,
configuration, LP64 layouts, selected instantiations, native translations, original
results, stale-header rejection and deliberately incompatible specialization first.

```sh
python3 tests/ring_import.py
lake build Theseus.Applications.CircularResults Theseus.Library.Ring.Client
lake env lean tests/framework/CircularOpen.lean
python3 fuzz/circular_clients.py --fixture
```

The refill fixture removes an item before filling again, forces overwrite, then
reads through a reference instead of removing the first element. Rejecting a full
push would give 13. The verified result is 14. The fixture checks rejection of the
wrong policy, missing recovery premise, duplicate contracts and stale import inputs.
The following Ephyra commands are opt-in.

```sh
EPHYRA_SEED=591157 EPHYRA_TESTS=1 python3 fuzz/circular_clients.py --boundaries
EPHYRA_SEED=591173 EPHYRA_TESTS=1 python3 fuzz/circular_clients.py --traversal
EPHYRA_REPLAY=591173:0 EPHYRA_TESTS=0 python3 fuzz/circular_clients.py --traversal
```

The default grammar uses the existing proof campaign's literal histories.
`--traversal` varies the capacity, inclusive bounds, register initializers and one or
two named traversals. The expected sequence is computed by slicing a Python list.
Only the translation, public contracts and answer enter the open client.
The driver compares fixed execution, coalesced exploration and four native
observations for generated programs. It checks the linked proof, witness, rejected
alternative and dependency/axiom reports independently. See the printed artifact
directory for digests, per-stage logs and measurements. Generation and observations
are outside the proof search environment.
