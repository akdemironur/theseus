# Ordered observations with several scalar inputs

In [threshold](shift.cpp) the search key is the signed sum of two
arguments. The pointer is between them. The function returns the first
position at which an element is at least the sum. On the example input
the two occurrences of 7 start at position 1. An empty array gives 0.
The following is the entire [verification command](Threshold.lean).

~~~lean
cpp_discover_scalar Shift.program "_Z9thresholdiPKiii"
  requires (fun xs x => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·) ∧
    -2147483648 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2147483647)
  ensures (fun xs x => xs.findIdx (fun y => decide (x 0 + x 1 ≤ y)))
~~~

The caller supplies a valid view, room for seven slots and signed
integer arguments. The domain makes the intermediate sum representable.
The proof covers the selected C++ definition with every input in that
domain and preserves the original array and caller blocks. The example
in `main` is illustrative. Only the function is selected for proof.

## Which predicate is the observation?

For `[7,7]` the first element at least 7 is at index 0. The first
strictly greater element has index 2, the array length. Both expressions
apply `findIdx` to the same list. A previous projection could identify
them during search. Replay still required the whole original contract.

[Extraction](../../../../Theseus/Framework/DiscoverCut.lean) now checks
the return binder on either side of an equality. It closes the expression
over the original array and the actual scalar parameter type. Both a
single integer and an indexed group of integers work. Uses of the final
array or answer inside the predicate disqualify it. Distinct direct
observations disable this projection.

The [reader](../../../../Theseus/Framework/DiscoverQuery.lean) applies
the closed expression to the current binders. Only a matching expression
gets the affine coordinate. Other leaves remain obligations and may
still give the [slice search](../../../../Theseus/Framework/DiscoverPost.lean)
a reduction. The [controls](CutBinding.lean) exercise a shadowed return,
conflicting predicates, changed keys, two spellings of a natural cast and a predicate inside arithmetic.
There is one observation coordinate. Mathematically equivalent expressions
with different syntax can be missed.

[CutReturn](CutReturn.lean) puts the return on the right of the equality.
It covers the full sorted domain of the original [lower bound](../Cut.lean).
[RegionCut](RegionCut.lean) adds a condition that no element exceeds the
key. Its strict cut is the length. Its non-strict cut can be smaller.
This extra restriction belongs only to this regression. Both commands
use the original [C++ file](../../scalar/search.cpp) and require unchanged
contents and six slots. The region command has the same single-key
interface as before.

## What the trace shows

The threshold loop has two source paths. Splitting `left != right` yields
four abstract edges. The [search](../../../../Theseus/Framework/DiscoverSearch.lean)
keeps their original numbers. Edges 1 and 3 correspond to inconsistent
guard cases. Edges 0 and 2 still have to decrease. The candidate `left`
fails on both. The chosen natural measure is `right - left`. The invariant
includes `left ≤ observation ≤ right ≤ length`. The two iteration paths
must still prove the actual comparisons, the store updates, safe reads,
the measure and progress. Lean checks initialization and exit as well.

The branch proof needs sortedness and the monotonicity of the selected
predicate. Removing sortedness leaves the pairwise order goal. Removing
the upper sum bound leaves `Fits (key 0 + key 1)`. Changing the contract
to strict inequality fails the comparison proof. A declaration of `mid`
inside the loop in an earlier trial stopped at statement analysis.
This version initializes `mid` before the loop and assigns it on each
iteration. The cost model here has fixed local storage.

## Development evidence

| Input | Command lines | Command tokens | File tokens | Initial rows | Emitted tokens |
| --- | ---: | ---: | ---: | ---: | ---: |
| Threshold | 4 | 73 | 89 | 2,330 | 1,160 |
| CutReturn | 4 | 74 | 102 | 1,400 | 1,224 |
| RegionCut | 5 | 94 | 118 | 1,400 | 1,240 |

Each succeeded on the first replay of the stated input. No application
proof body, lemma or hint was supplied. The [independent audit](OrderedAudit.lean)
adds 945 tokens and the projection controls add 1,504. The seven changed
shared Lean sources grew from 10,705 to 11,021 tokens relative to
`2d469e8`. Counts use [charge](../../../../verification/deterministic/scalar-cost/discovery.py)
on the command up to `#print`, each full file, and the indented commands
from the emit trace. The latter counts rendered scripts. It excludes
term definitions introduced directly by elaboration, the imported
translation and the separate review files. These public examples have
no independent transfer credit.

With the project dependencies installed, use the following from the
repository root. The [script](check.sh) checks both translations,
compares the independent statements and dependency requirements, checks
29 named modules in the kernel and exercises the three negative controls.
Supply an unused absolute directory for the logs.

~~~sh
lake build theseus Theseus.Framework.Discover Theseus.Framework.ScalarPack
lake env bash tests/framework/discovery/cuts/check.sh "$out"
~~~
