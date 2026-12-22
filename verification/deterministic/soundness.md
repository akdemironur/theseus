# What the checked programs guarantee

This delivery covers the deterministic verifier, public applications and
focused soundness checks on prepared dependencies. The [phase accounting](accounting.md)
records work across phases 0 through 13. The [capability map](matrix/capabilities.md)
identifies 2,113 source locations in 1,352 files. Its 49 rows with checked
examples, 19 partial rows and seven reserved rows describe the original
experimental matrix. They are not a success rate. No performance, blind
transfer, independent release approval or first-attempt claim follows from
this delivery.

To try the verifier, start with the [offline tutorial](tutorial/README.md).
For a source edit that breaks a proof, use the
[return and cell counterexamples](../../tests/framework/discovery/concrete.md).
A failed proof search leaves a goal or diagnostic. A refutation additionally
requires a theorem that contradicts the requested claim.

## Array calls

The [two read-only calls](../../tests/framework/discovery/strong/README.md)
use the original `const int* data, int size, int key` parameters. Each
declaration takes three lines including its command, precondition and
result. No application helper, invariant or proof body is supplied.
The length must fit a nonnegative signed 32-bit integer. The caller also
supplies a valid input view and enough machine capacity.

* [Lower](../../tests/framework/discovery/strong/StrongLower.lean) needs
  nondecreasing input. It returns the first index whose value is at least
  the key, including the first duplicate, or the length when absent.
* [Count](../../tests/framework/discovery/strong/StrongCount.lean) requires
  no ordering. It returns the number of matches.

Both calls terminate, check reads and signed operations, preserve the input
blocks and return zero on an empty view. A null empty view is admitted.
The [explicit mutable interface](../../tests/framework/mutable/README.md)
allows a domain, frame, result, loop invariant and decreasing measure.
Its four providers use allocated views. The separate
[discovery interface](../../tests/framework/discovery/regions/README.md)
infers loop facts and measures. It also has [empty-view wrappers](../../tests/framework/discovery/empty.md).
Neither route needs application-specific Lean proof steps for these examples.

| Function | Postcondition in addition to the checked frame |
|---|---|
| `dutch_flag` | For values from 0 through 2, a nondecreasing permutation |
| `reverse` | Exact reversal |
| `partition` | A permutation with the returned cut separating values below the key from all others |
| `remove_if` | Stable prefix excluding the key, its length as the return value, original cells beyond the prefix |

On the current engines, named kernel replay checked 20 discovery and five
explicit-route modules. The ten application proofs and seven empty wrappers
reported only `propext`, `Classical.choice` and `Quot.sound`. The same
engines rejected a different count result, excessive length, missing
progress, lost reverse store and invalid write permission. The stalled
loop exhausted 228 candidate measures. The [search record](../../tests/framework/discovery/README.md)
describes bounded affine and lexicographic inference, unsuccessful first
attempts and subsequent development. A bounded procedure can miss proofs.
See [input accounting](accounting.md#array-inputs-and-work-charged) for
shared support, user input and generated work.

## From rules to applications

* [Joint loop, transport and revalidation](status.md#three-kernel-theorems-and-their-applications)
  connect a paid test to its actual successor, move a local judgment under
  a checked realization and reuse a proof under checked dependency coverage.
  The retained records for these cuts match 84 source entries across 14
  manifests. Fourteen replay inventories account for 105 module appearances
  and the application logs contain 235 axiom reports. The coverage lemma is
  checked transitively by the revalidation proof. See the [dependency
  checks](core-audit.md) for the rules and barriers in the shared audit.
* [Five invocations](../../tests/framework/invoke/README.md) give 42, 17,
  0, 20 and 7. [Public law resolution](../../tests/framework/invoke/search/README.md)
  separately checks the two-library consumer and two ownership clients
  using one compiled engine. The original [visibility study](invoke-audit/availability.md)
  and the newer isolated scopes have different available proof environments.
  Domain laws and the decoder remain authored. The [specification reader](spec-audit/README.md)
  distinguishes twelve claims with proof evidence from five notices.
* The [finite stack](../../tests/framework/finite-hidden/README.md) covers
  36 provider rows and legal finite sequences with enough room. The nine
  calls return 20,120,111. The initial provider and caller failed. The
  later proof uses corrected shared rules. It gives no frozen first-pass
  success.
* The [commuting edit](edit-package/README.md) preserves the two-library
  answer 7, 19 slots and ordered destruction. The current BA getter constructs
  its header premise directly. The focused check used the retained edited
  inputs and re-elaborated the 19 affected modules, including the package
  audit and both link checks. Named replay acknowledged all 19. Each link
  matched eight endpoints. The projected graph retained 39 declarations
  and 40 edges. The 82 assumption reports included the 24 package claims.
  [Changing the increment](edit-package/reject.md) instead gives 8.
  The original projected link was recorded retrospectively.

## Evidence boundary

The proofs concern the imported Theseus program under the stated input,
execution and resource assumptions. The native translation, external C++
toolchain and prepared dependencies remain part of the trust boundary.
Focused kernel checks name modules explicitly. Retained observations
originate at their documented revisions and can overlap. Later application
checks supplement earlier evidence without changing the original trials.
See [small limits](accounting.md#four-small-examples-that-expose-the-limits)
for manual invariants, lifetime premises, correspondence and replay limits.
