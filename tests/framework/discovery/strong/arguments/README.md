# Read-only loops with several scalar arguments

Both [functions](scalars.cpp) use the same [discovery command](../StrongDiscover.lean)
as [lower_bound and count_equal](../README.md). A caller writes the
contract over the input list and the extra integers in declaration order,
omitting the pointer and length. No proof steps, invariants, measures,
role assignments, signedness hints or helper lemmas occur in either provider.

~~~lean
cpp_discover_scalar Sample.program "_Z6windowiPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs x => xs.countP (fun y => decide (x 0 ≤ y ∧ y < x 1)))
~~~

[Window](Window.lean) counts values in a half-open interval. Neither the
input nor the endpoints have to be sorted. The proof maintains the count
on the visited prefix. It ranks successive states by `length − i`.

~~~lean
cpp_discover_scalar Sample.program "_Z6offsetiiPKiii"
  requires (fun xs x => xs.length ≤ 2147483647 ∧ -2147483648 ≤ x 0 ∧ x 0 + xs.length ≤ 2147483647)
  ensures (fun xs x => x 0 + xs.countP (fun y => decide (y < x 1 ∨ x 2 ≤ y)))
~~~

[Offset](Offset.lean) starts at a signed base, decrements `j` before
reading, and increments at most once per cell outside the interval.
The precondition leaves room for every increment. The proof tracks a
suffix, with `j` as the rank. For the empty array the two results are
zero and the base. On the array in `main` the results are 3 and 4.
Only the two functions are selected for verification.

## What is checked

1. [Flow](../../../../../Theseus/Framework/MutableFlow.lean) finds one
   length in the guard or the substituted initializers of its operands.
   It leaves the full order of the selected definition intact. With two
   or more additional integers the Lean type of `x` is `Fin n → Int`.
   The previous scalar type stays in place for one key. The two layouts
   here have four and five formals and each body has two locals.
2. [Pack.Valid](../../../../../Theseus/Framework/ScalarPack.lean) checks
   the parameter permutation, parameter types, names, receiver exclusion
   and direct integer result. The proof uses `Pack.params` on the actual
   view. A permutation alone cannot tell whether two integers have the
   intended meaning. [ArgumentAudit](ArgumentAudit.lean) independently
   states both complete judgments, including their domain, argument
   values, result and six or seven private slots.
3. [Search coordinates](../../../../../Theseus/Framework/DiscoverSpace.lean)
   after the physical locals hold extra immutable inputs. Their images
   are identities. The [contract reader](../../../../../Theseus/Framework/DiscoverQuery.lean)
   recognizes in-range literal projections. Other expressions can remain
   opaque in search. [Rendering](../../../../../Theseus/Framework/DiscoverRender.lean)
   uses actual parameter projections and omits all virtual locals from
   the execution state. Replay uses only the original paths and bindings.
4. Both `correct` theorems retain the original `Scalar.Contract`, including
   the incoming memory prefix, every gathered argument order, progress,
   checked arithmetic, retirement of private slots and the caller continuation.
   [WindowClient](WindowClient.lean) reindexes the contract to a pair,
   proves the expression rule for arbitrary permutations of pure arguments
   and the indexed slice rule with a frame, and calls the function at a null
   empty view. The audit checks the corresponding empty call for Offset.
   Signed range assumptions on the incoming numbers require evidence.
   `Pack.bounds` recovers them from bounds on the actual numeric operands.

## Initial values as bounds

For each direction `f` the [proposal pass](../../../../../Theseus/Framework/DiscoverSearch.lean)
compares the coefficients of its simultaneous images with the coefficients
of `f`. It considers a nonpositive change in the constant term on every
path, with at least one strict change. It proposes `f − f(initial) ≤ 0`,
skipping fixed coordinates, unrepresentable changes and duplicate rows.
The entry and successor checks, inductive elimination and Lean replay
still apply. This can bring several initial inputs into a bound whose
direction mentions only a few local variables. The rank pool is unchanged.

Offset originally reached the increment without an upper bound. Across
its three concrete paths `j + result` changes by zero or minus one.
The new search adds four candidates to 888 and keeps
`j + result ≤ size + base`. Combined with `j ≠ 0`, nonnegativity and the
domain, this proves the increment fits. The trace's six abstract edges
include both signs for `j ≠ 0` before filtering impossible cases.
[BoundChecks](BoundChecks.lean) also exercises an initial sum of three
inputs, changed and stationary branches, incompatible updates, unknown
images and swapped projections. [RoleChecks](RoleChecks.lean) checks
the old mutable boundary, length selection, writes and budgets.

The search requires one or more physical locals. Their count plus the
number of extra integers beyond the first is limited to five. It retains
the parent limits of 128 abstract edges and 4,096 initial rows. New bounds
use only the remaining row budget. Search may omit a useful projection,
miss a nonlinear change or fail to find a ranking. Read-only bodies must
end in a scalar return and have no array writes. This extension covers
affine and slice observations. The later [ordered example](../../cuts/README.md)
uses a sum of two scalar inputs. Mutable entry points retain their earlier arity.

## Source counts

These are public development examples. The extension was developed on
both, including the failed first Offset proof. There is no transfer score.

| Function | Input lines | Input tokens | Physical file tokens | Candidates | Selected emitted lines | Emitted tokens |
|---|---:|---:|---:|---:|---:|---:|
| Window | 3 | 49 | 65 | 474 | 75 | 826 |
| Offset | 3 | 67 | 83 | 892 | 75 | 825 |

The [meter](../../../../../verification/deterministic/scalar-cost/strong.py)
charges the displayed roles, binding, layout, annotation and script on
the final first proposal. Internal terms and syntax-built declarations
are outside these emitted counts. The C++ file costs 205 tokens and the
imported translation 4,797. The separately written client costs 1,666
tokens. Its evidence is additional to both providers. The audit costs
1,048 and the two synthetic check modules 2,465. These are source counts
and carry no timing claim.

| Whole-file support | Before (`aa2cd7c`) | Current | Change |
|---|---:|---:|---:|
| 31 discovery dependencies | 59,762 | 60,698 | +936 |
| Five scalar replay modules | 4,464 | 4,761 | +297 |
| ScalarPack | 0 | 1,367 | +1,367 |
| Union | 64,226 | 66,826 | +2,600 |

## Reproduction

From the project root with the CLI available, use

~~~sh
lake build Theseus.Framework.Discover Theseus.Framework.ScalarPack
out=$(mktemp -d)/arguments
lake env bash tests/framework/discovery/strong/arguments/check.sh "$out"
python3 -IB verification/deterministic/scalar-cost/strong.py --arguments "$out"
~~~

The [script](check.sh) imports the C++ source and checks its readback,
pins the common modules during provider compilation, audits the proofs
and checks nineteen named acknowledgments. `Window.log` and `Offset.log`
show eliminated candidates and the chosen ranks. Five controls compare
the diagnostic location and residuals. Reversing the thresholds in the
specification or making the upper endpoint inclusive leaves an incorrect
count. Dropping the upper bound leaves two increment checks open. Stalled
progress fails rank search and an ambiguous length fails analysis. The
changed C++ sources are imported only. The pure client control additionally
shows a valid integer role swap changing the sample answer from 3 to 0,
while a misplaced pointer fails the binding check.
