# From a C++ requirement to a reviewed theorem

Review the input domain, return value and side effects on the application’s
own translation unit. Check the model assumptions before replaying the proof.

## Choose an entry point in an existing build

Start with `theseus catalog --project --compile-commands build/compile_commands.json --json`.
Check `complete` and inspect failed entries in `units`. Select a task by
signature and build, using `rank` for a first pass. To narrow discovery to
one file, replace `--project` with `--tu src/readings.cpp`.
The [CMake regression](../tests/terminal/catalog_source.py) compiles 18 SDK
translation units in one object library, then checks the project results
against a separate scan of each file. It finds 59 read-only and 34 mutable layouts without
writing a target. That measures discovery. To check a specific claim,
review the input domain and effects with the owner, use `previewArguments`
and verify the locked implementation.

## Check the generated contract

| Procedure | Regression check |
| --- | --- |
| Pin a build entry per target. Register independent targets concurrently with explicit names. | [Two macro values, a second file and two separate replays](../tests/terminal/target_entries.py) |
| [Preview and start](QueryContracts.md) select, translate and prepare the files in one invocation. | [Byte-for-byte previews, conflicting names and simultaneous registrations](../tests/terminal/start.py) |
| Generate both author files for eight query contracts. Review parameter roles explicitly. | [All eight operations, reordered parameters and a deliberately wrong objective](../tests/terminal/query.py) |
| Ask for an input on which the contracts disagree, including domain membership. Turn the answers into checked Lean statements. | [Question lower bound and separating pair](../tests/terminal/Interview.lean), [decision tree and changed-spec control](../tests/terminal/spec.py) |
| Require caller memory and an argument stack for every admitted query in the locked claim. | [Caller construction](../Theseus/Framework/ScalarWitness.lean), [zero-space rejection and call observations](../tests/terminal/spec.py) |
| Give every agent an explicit target with its own build entry. Ignore changes to the active name and unrelated declarations for those snapshots. | [Live session, changed signature, repinned build and implicit selection](../tests/terminal/parallel_targets.py) |
| [Use the returned slice](../Theseus/Framework/TransformVoid.lean) to prove the caller can observe an impossible value at one cell. | [Wrong reversal endpoint, wrong color comparison and excluded inputs](../tests/terminal/refute_void.py) |
| Run `refute-transform` on the reviewed lock before accepting a new translation. Replay the library evidence and save the C++ regression predicate. | [Corrupt suffix, wrong split and broken swap](../tests/terminal/refute_transform.py) |
| [Generate a mutable contract](Terminal.md#verify-an-in-place-transformation) with `--transform`. The SDK supplies the loop invariant and ranking search. | [Preview, verify three functions and reject an inverted filter](../tests/terminal/transform.py) |

The [mutable interview](../Theseus/Terminal/TransformInterview.lean)
asks for the final contents as well as the return value. A single
`[1,0,2,1]` input with key `1` distinguishes twelve boundary contracts even
when a partition can return several orderings. The
[Lean proof](../tests/terminal/TransformProbe.lean) covers every possible
answer and proves four cells are necessary. Prefix membership identifies
the comparison. Each stable filter changes multiplicities on this input,
while all partitions preserve them. The
[example equivalences](../Theseus/Framework/TransformExamples.lean)
connect the executable buffer checks to the per-cell obligations used
by the generated statement. The [CLI test](../tests/terminal/transform_examples.py)
also checks alternate orderings, empty buffers and rejected suffix edits.

For a void call without a scalar the same input gives thirteen distinct
final arrays. The interview uses a shorter one, `[0,2,1]`. Reversal
and rotation coincide below length three. Among all 27 triples in the
domain of `sort-012`, [only one separates the thirteen operations](../tests/terminal/TransformProbe.lean).
The [pointwise rules](../Theseus/Framework/TransformMap.lean) connect
eleven loop postconditions to executable array updates. For example, a
rotation reads the next original cell everywhere except at the last
position, which receives the original first cell. The generated claim
uses one update for all lengths including zero. The
[rotation regression](../tests/terminal/refute_void.py) changes only that wraparound.

The C++ draft describes [adjacent views](https://eel.is/c++draft/range.adjacent.overview)
as overlapping groups of references. For an in-place rewrite, the requirement
has to specify when the values of those references are read. Our
[pair operations](Terminal.md#check-changes-between-consecutive-readings)
use both original values. Walk forward so a store at index `i` leaves
the inputs to pair `i+1` available. The two extrema preserve the final cell.
The four flags write zero there. Check a tie in addition to the three-cell
interview input to exercise equality.

For a flag determined solely by the order of the two inputs, a rule
assigns a bit to each of rise, tie and fall. The
[coverage theorem](../Theseus/Framework/PairCoverage.lean) proves that
example outputs distinguish all eight rules exactly when the inputs
exercise all three cases. An absent case lets two rules disagree only
on that case. No pair crosses from one example to the next. A single
input needs at least four cells. The suggested `[0,2,1,1]` achieves this.
This guarantee assumes a trailing zero and says nothing about an
implementation that also depends on the index, magnitudes or history.
The proof of `App.result` checks the implementation separately.

For a void call with a scalar, ask instead about `[1,3,4]` with key 2.
For example, a floor gives `[2,3,4]`, a cap gives `[1,2,2]`, and stamping
the suffix with its indices gives `[1,3,2]`. The [minimality proof](../tests/terminal/TransformProbe.lean)
shows why this input differs from the one used by `sort-012`. The limit
must be at least 2 to distinguish zeroing a prefix from numbering it.
On any array of zeros, ones and twos that limit makes filling the array
and applying a floor indistinguishable. Three cells suffice for all nine
operations and every shortest input requires key 2.

Every shortest separating input also omits the key. A three-cell input
containing 2 either lies on one side of the limit, so a clamp acts like
a fill, or has a value on each side. In the latter case a suffix operation
coincides with a clamp or with `zero-key`. To force an observable change
for all nine operations as well, four cells are necessary and sufficient.
Try `[1,3,2,4]` and key 2. The
[diagnostic theorem](../tests/terminal/TransformWitness.lean) checks
that every catalogued transform's `effectExample` selects it uniquely
and excludes an unchanged buffer, even when the return value is correct.

The [update theorem](../Theseus/Framework/TransformUpdate.lean) ties
the same executable output to both parts of the claim. Cells inside the
region follow their update rule. Cells outside retain their original
values on return. The [mutation test](../tests/terminal/refute_update.py)
changes an index bound, a value inside the region, and a comparison
that determines which readings are protected.

This distinction matters when porting a specification. The
[Dafny reference](https://dafny.org/v4.5.0/DafnyRef/DafnyRef#sec-modifies-clause)
describes restrictions on individual writes. The
[ACSL manual](https://www.frama-c.com/download/acsl.pdf#page=26)
explains frame conditions in terms of values at return. In Theseus
the [automation](../Theseus/Framework/MutableInfer.lean) asks for
`Within` on each store. The generated public claim uses `outside` for
the final contents. A rejected self-assignment alone gives no evidence
of a wrong final value.

## Which writes can a caller disprove?

A bad return or an impossible value at one index gives a short,
replayable counterexample. For example, with `drop_code([-2], -2)` the
new length is zero. A write of `7` to cell 0 still violates the promise
to keep the discarded suffix intact. The [observation proof](../tests/terminal/TransformObservation.lean)
characterizes what checking a given final buffer position by position can
establish. At the original length, all cells determine an exact update.
For stable filters, adding the returned count recovers the entire relation.

For unordered partitions, `[0,1]` with pivot `2` allows a zero in either
slot. The incorrect output `[0,0]` passes both individual checks. The
`finite_counts` theorem proves it suffices to also compare counts for
each distinct **input** value. An extraneous value already fails a cell
check. Discovery now inspects a single returned buffer. On a mismatch,
[the caller](../Theseus/Framework/CountContinuation.lean) counts one
value across the whole slice after a fresh call. The
[proof](../Theseus/Framework/CountObservation.lean) ties every load to
that same execution. The [end-to-end test](../tests/terminal/refute_multiplicity.py)
checks a native example and replays its negative claim independently.

## Review changes before retrying a proof

A successful proof can hide a narrower contract. For example, replacing
`count-lt` with `lower-bound` can make every unsorted input disappear
from the obligation. [Compare the two generated specs](QueryContracts.md#catch-a-change-in-the-requirement-before-proving-it)
before starting another proof search. Ask whether original examples still
hold, whether the caller has enough space and which inputs were excluded.

The [query integration test](../tests/terminal/query.py) compares all
64 ordered pairs of real named specs. The [independent checks](../tests/terminal/diff_query.py)
use Python comparisons and binary search to validate the emitted inputs.
Of those 64 pairs, 24 have different domains and 52 have a return
disagreement on the common domain. Those groups overlap. An unchanged
return on sorted inputs does not justify dropping the other inputs.

[Lean checks two coverage properties](../tests/terminal/Interview.lean)
of the named predictors. A single inversion `[1,0]` at key 0 detects
every difference in their input domains. If both predictors agree on
`[-1]`, `[0]` and `[1]` at key 0, they agree on all inputs admitted by
both. The proof uses the sorted-list identities for lower and upper
bounds. This result concerns the eight named prediction functions.
It leaves custom filters, memory layout, translation and C++ execution
as separate questions.

For two custom count filters, [the coverage theorem](../tests/terminal/FilterCoverage.lean)
uses the actual `CountWhere.probes` and `CountWhere.count`. It rounds
each reading to a nearby tested value while preserving its order
relative to every literal from **both** predicates. It chooses an
equal or adjacent key on the correct side, with room at the signed
endpoints. Every comparison keeps its truth value, so the result
extends from singletons to lists. Recheck with

```sh
lake env lean -DwarningAsError=true tests/terminal/FilterCoverage.lean
```

The same file proves `mixed_no_mismatch_iff` and its reverse for a named
operation paired with a custom predicate. A named count contributes one
comparison against the key. On sorted lists, binary search returns the
length of the prefix preceding its stopping point. This is a count
using `<` for lower bound and `≤` for upper bound. Neither comparison
introduces another literal. The original probes therefore suffice on
the common domain. The SDK test adds 16 comparisons between each name
and its corresponding filter in both directions, plus two comparisons
with the sensor filter that require both kinds of witness.

The same scan can have several equivalent predicate spellings. For
each scan and both integer flags, `scan_no_mismatch_iff` characterizes agreement on signed
32-bit elements and keys. On one element, each scan reports different
results for a hit and a miss. This recovers agreement of the predicates
on every element, including every reversed prefix used by longest-run
search. Use `int32Aliases` to review a representative when the remaining
choices use the same scan. Preserve the original spec and lock.

A prefix of matches ends at the first miss. The same relationship
holds between a suffix and distance from the last miss. In
[FilterCoverage](../tests/terminal/FilterCoverage.lean),
`find_leading_no_mismatch_iff` and `since_last_trailing_no_mismatch_iff`
justify comparing these pairs on joint singleton probes. For example,
`--prefix-where` with `x ≥ key` and `--find-where` with `x < key`
agree on every signed input. Changing the latter to `x ≤ key` gives
a witness at equality. The [run interview](QueryContracts.md#ask-which-run-to-measure)
uses a five-element question to separate four operations that agree
on all singletons.

## From element filters to adjacent readings

The C++ draft's [adjacent search](https://eel.is/c++draft/alg.adjacent.find)
compares neighboring elements. Its [sorted-prefix operation](https://eel.is/c++draft/is.sorted)
reports the end of a sorted prefix. These operations motivate tracking
a predecessor in the loop invariant. The first implementation in
Theseus counts transitions across batches. It takes an explicit seed so
that the first reading in each batch also has a predecessor. See the
[six comparison contracts](QueryContracts.md#count-transitions-between-readings).

[Adjacent search](QueryContracts.md#find-the-first-matching-pair) now
works with a pointer and length. For `[2,2,1]` the nondecreasing prefix
has length 2. The violating pair starts at index 1. The proof checks
both reads in range, including when only the final pair matches.
[The interview test](../tests/terminal/Adjacent.lean) proves a lower
bound on the largest group after one question. On every first pair,
three comparisons hold. All three left-endpoint searches therefore
return 0. Without a pair all twelve answers coincide. The adaptive
interview reaches this lower bound of three in the worst case and
separates all survivors with one more question.

[Whole-slice order checks](QueryContracts.md#check-ordering-across-the-whole-slice)
distinguish universal and existential requirements on empty input.
[Four binary answers suffice](../tests/terminal/OrderFlags.lean) and
a three-question decision tree has too few leaves. For a nondecreasing
order check the generated call theorem uses the same `Pairwise`
predicate as binary search. The [negative control](../tests/terminal/order_flags.py)
omits the last pair and accepts `[1,0]`.

[First-violation explanations](QueryContracts.md#explain-the-first-violation)
connect a failed flag to the length of its longest ordered prefix.
A single statement covers every candidate prefix length. The comparison
must be transitive to obtain a global pairwise guarantee. For equality,
`[7,7,-1]` has a constant prefix of length 2. In contrast, distinct
neighbors in `[1,2,1]` cannot establish that all elements differ.

For [running balances](QueryContracts.md#track-the-lowest-or-highest-balance)
a proof of optimality needs a prefix that reaches the answer as well
as an inequality for every prefix. Both follow from the scan in
[ScalarExtrema](../Theseus/Framework/ScalarExtrema.lean). Returning a
change instead of the new total can look correct when the initial
balance is zero. The [end-to-end test](../tests/terminal/balances.py)
changes this assignment with a nonzero seed and replays the refutation.

The [definition of an upper record](https://www.cambridge.org/core/journals/probability-in-the-engineering-and-informational-sciences/article/new-measure-of-inaccuracy-for-record-statistics-based-on-extropy/FFD6D8C4F7642052B0345DA5CA6C7085)
compares a reading against all previous observations. The
[record counter](QueryContracts.md#count-new-records) checks this condition
against the caller's prior record and the earlier entries in the batch.
[Prefix and composition laws](../Theseus/Framework/ScalarExtrema.lean)
justify keeping a single extremum. [A regression](../tests/terminal/records.py)
moves the assignment outside the branch and replays the resulting
overcount from an archived query and bundle.

For a scalar parameter, [three inputs](QueryContracts.md#infer-the-role-of-an-integer-parameter)
distinguish all 46 named queries, including [first matching windows](QueryContracts.md#find-the-first-matching-window),
[window sums and starts](QueryContracts.md#find-the-best-fixed-width-sum),
records, balance extrema and the largest ordered rise or drop. [Ordered change proofs](../Theseus/Framework/ScalarExcursion.lean)
pair each reading with the best starting point available so far.
The [test](../tests/terminal/excursions.py) independently enumerates all
ordered pairs and replays a regression that forgets the earlier low.
[Lean checks the selector](../tests/terminal/Interview.lean). The adaptive
questions leave at most eight, then three, then one candidate. In the
worst case [three questions are necessary](../tests/terminal/WindowFirstOptimal.lean)
even if the second input depends on the first answer. For the original 18
queries, [two triples are optimal](../tests/terminal/KeyedOptimal.lean).
The twelve counters in that subset require twelve distinct answer pairs.
None can return zero twice without making two other counters agree. [The end-to-end test](../tests/terminal/keyed.py)
also uses a domain exclusion to distinguish binary search from counting.

[First crossings](QueryContracts.md#stop-at-the-first-threshold-crossing)
combine [partial sums](https://eel.is/c++draft/partial.sum) with
[first-match search](https://eel.is/c++draft/alg.nonmodifying). Use
`prefix-eq` to find a return to the starting balance with key zero.
For `prefix-ne`, an initial run of zeros delays the first departure.
Computing
all sums eagerly could overflow after an early hit. The
[stopping rule](../Theseus/Framework/ScalarStops.lean) proves an update
before the comparison on each visited iteration. `Audit.appendCall`
extends a successful search to a longer input using only length and
element bounds for the extension.

[Motion and deviation](QueryContracts.md#measure-motion-or-deviation-from-a-target)
both add absolute differences. The fixed target gives the
[L1 distance](https://docs.scipy.org/doc/scipy/reference/generated/scipy.spatial.distance.cityblock.html)
to a constant sequence. For motion, prepend the previous reading,
take [adjacent differences](https://eel.is/c++draft/adjacent.difference)
and skip the copied initial value. Theseus verifies explicit loops for
these computations. The [laws](../Theseus/Framework/ScalarDistance.lean)
cover safe arithmetic and the change of reference at a batch boundary.
[Lean checks](../tests/terminal/Interview.lean) the interview domain,
the shortest distinguishing input and the two answers in the full set.

The C++ draft's [slide view](https://eel.is/c++draft/range.slide.overview)
defines the candidate intervals for a fixed width. Theseus adds a
fallback of 0 for sums and −1 for starts on safe short inputs. The [prefix laws](../Theseus/Framework/ScalarWindow.lean)
connect the rolling sum to these intervals. The proof checks each
intermediate against the [expression range rule](https://eel.is/c++draft/expr.pre#4).
It works with explicit loops. The library adaptor itself is outside
this planner's scope.

The [test](../tests/terminal/windows.py) sums each slice independently,
checks both ways of spelling the subtraction, rejects an addition before
removal and replays a reversed comparison on two negative window sums.
A caller with an input range can [prove arithmetic safety once](QueryContracts.md#discharge-the-machine-bounds-from-a-sensor-range)
for any stream length that fits the C++ interface.

For the [first matching window](QueryContracts.md#find-the-first-matching-window),
the [proof](../Theseus/Framework/ScalarWindowSearch.lean) keeps the
first hit stable when appending more readings. The [test](../tests/terminal/window_first.py)
checks the six comparisons against direct sums and replays a regression
where the implementation skips a zero sum. Only operations up to the
first hit must fit, including the intermediate after eviction.

For a function that returns the **optimal start index**, the proof tracks
the rolling sum, the best full sum and the position together.
On `[1,2,1]` with width 2, both windows total 3. The
[first maximum rule](https://eel.is/c++draft/alg.min.max) chooses index
0. A last-maximum policy chooses 1. In Lean, [both choices](QueryContracts.md#recover-the-first-or-last-optimal-window)
recover the same value. [A single probe](../tests/terminal/ArgExtrema.lean)
with five readings at width 2 separates the four start policies and
both sums. Four full windows are necessary to distinguish four indices.
The [index test](../tests/terminal/window_indices.py) changes `>` to
`>=` in the [C++ loop](../examples/terminal/windows/indices.cpp).
The sum stays the same. A checked counterexample exposes the changed
index and can be replayed from the archived query and bundle.

For an array and length, [the slice interview](QueryContracts.md#infer-a-slice-query)
adds two extremal values, four extremum indices and four contiguous
sum policies to the neighbor queries below. [Lean checks](../tests/terminal/Slice.lean) that every
answer path selects its target within four questions and that six fixed
inputs distinguish all 46 candidates offline. With at most three entries
per input, [six is optimal](../tests/terminal/SliceOptimal.lean).
To distinguish each of three counts from its flag, both comparisons
must hit. To distinguish each of three runs from its prefix, only the
second comparison must hit. One triple can cover only one of these six
pairs. The [generation test](../tests/terminal/slice.py)
compares the preview against an explicit choice, repeats generation and
checks the proof on the C++ implementation.

The distinction between [Kadane's two maximum subarray algorithms](https://www.mdpi.com/1999-4893/16/11/519)
matters for an all-negative array. The [dedicated interview](QueryContracts.md#find-the-best-contiguous-sum)
also asks about the symmetric choice for all-positive arrays and minimum sums.
One example always leaves at least two of the four policies indistinguishable.
[ScalarSubarray](../Theseus/Framework/ScalarSubarray.lean) proves that the scan
attains its optimum over all eligible decompositions of the input. The
[regression test](../tests/terminal/subarrays.py) independently enumerates
intervals, changes the restart threshold and replays a refutation.

Agents can [choose among all 36 contracts](QueryContracts.md#infer-a-query-about-neighbors)
without knowing whether the result is a position, count, integer flag or
longest run. [The combined interview](../tests/terminal/neighbors.py)
replays every possible choice using independent predictors. Three triples
with two ties, two rises or two falls leave at most two possibilities.
A fourth question can distinguish flags on empty input or separate
a prefix from a later run using a mixed triple.
[Shorter inputs](../tests/terminal/OrderFlags.lean) cannot distinguish
a rise count from its flag. The twelve flag contracts alone require
at least four binary answers in the worst case.

[Unseeded pair counts](QueryContracts.md#count-pairs-within-a-slice)
return zero on empty and singleton slices. On `[1,2,3]`, two rises
distinguish a count from a flag. The [boundary law](../tests/terminal/Transitions.lean)
equates the count on a nonempty input to a seeded count on its tail
with the first reading as seed. The same law transfers the lower bound
for the size of a separating example.

[Longest intervals](QueryContracts.md#find-the-longest-ordered-interval)
require tracking the current suffix and the best length so far.
The [proof](../Theseus/Framework/ScalarRunLength.lean) recovers an
actual contiguous slice of the original list. For a known length query,
[one nine-element input](../tests/terminal/PairRuns.lean) distinguishes
all six comparisons. A shorter input cannot do so. Each pair matches
three predicates, and for one predicate an interior failure must
separate its first and last matches.

[Extremum positions](QueryContracts.md#locate-a-minimum-or-maximum)
make tie handling explicit. The [C++ draft](https://eel.is/c++draft/alg.min.max)
selects the first maximum for `max_element` and the last maximum for
`minmax_element`. Theseus verifies equivalent index policies on imported
loops. [Four elements suffice](../tests/terminal/ArgExtrema.lean) for a
single question and fewer cannot separate all four policies. A
[mutation](../tests/terminal/arg_extrema.py) from `<` to `<=` changes
only the chosen position on tied minima.

## Operating loop for an agent

1. Extract requirements and expected results independently of implementation
   outputs. Run `theseus spec --examples cases.json --json` for a query.
   For an unknown operation and predicate, use [`--infer-where '[0]'`](QueryContracts.md#infer-a-filtered-operation-from-examples)
   with the relevant literal thresholds. This covers twelve filtered operations.
   Use a narrower family when the requirement establishes one. For a 0/1 result use `--infer-flag '[0]'`
   and ask what should happen on empty input. For a filtered total
   from zero, use `--infer-sum '[0]'`. Answer from the requirement. Leave genuinely
   unknown intent open.
2. Use `theseus start --target NAME --function SIGNATURE --tu FILE --preview --json`
   with the chosen `--contract` or `--examples` when applicable. Inspect
   the build flags, parameter order, domain, objective and memory frame.
   For unsupported shapes, omit the named contract and author a manual one.
3. Drop `--preview` to create a fresh target. Review the actual generated
   files. Record the reviewed lock independently of the proof workspace.
   Use explicit targets for every command in a shared project.
4. Use `check --json`, `goals` and [session trials](TerminalAPI.md) for
   feedback. When a step fails, distinguish a translation failure, an open
   proof and an observed mismatch. Keep the agreed spec fixed.
5. For a semantic statement, require `trust --expect-lock DIGEST --json`
   and the [semantic boundary and empty-kernel replay](Trust.md).
   Record coverage gaps and external translation assumptions with the
   theorem. A library-profile proof has a different boundary.
6. For a changed query, run [check-change](QueryContracts.md#check-a-change-in-ci)
   with the original reviewed digest before refreshing the import. Use
   [counterexample](QueryContracts.md#find-a-counterexample-after-a-source-edit)
   to search directly. Save the evidence, both digests and the source
   revision. An inconclusive search still requires a proof.
7. If the generated proof left obligations, take `proofAttempt.script`
   and `proofAttempt.diagnostics` from the same response. Edit a copy and
   [try the candidate](QueryContracts.md#try-an-agent-proof-in-a-separate-file)
   with `check-change --proof proposal.lean`. Keep the reviewed lock.
   If the result is `refuted`, inspect the witness before further proof work.
   To [compare alternative proofs](QueryContracts.md#compare-several-proof-candidates),
   submit the files together. The [candidate test](../tests/terminal/proof_candidates.py)
   compares a file with an unrelated theorem and two valid scripts. The
   first valid script must be the one present in the replayed bundle.

For an independent implementation or a fresh checkout, [reuse a reviewed
query](QueryContracts.md#reuse-a-reviewed-query-in-another-project).
The [transfer test](../tests/terminal/transfer_query.py) moves the original
checkout out of reach and leaves a broken proof in the archive. A
renamed function in the second project receives the same statement and
a fresh proof. Swapping the two integer roles or changing the slot
budget stops generation before any project files are written.
The [single-file transfer test](../tests/terminal/pack_query.py) excludes
the author's proof and checks that changing the lock, translation or
source receipt invalidates the package.

When the new function name is unknown, [match the query to local definitions](QueryContracts.md#find-functions-that-fit-the-query).
The [selection test](../tests/terminal/match_query.py) finds two compatible
layouts in a file with five definitions. It runs both generated commands
without editing them. One proves the requirement and the other proves a
counterexample. The other three definitions have swapped integer roles,
an extra private slot or an incompatible signature.

When the agent only needs a CI verdict, [check the package directly](QueryContracts.md#check-a-fresh-checkout-without-registering-a-target).
The [fresh checkout test](../tests/terminal/check_query.py) runs on
a renamed function with no project state. It verifies the original loop,
then changes equality to inequality. The failed example shrinks to
`[-7]`, key −7, expected 1 and observed 0. Both outcomes require independent
replay against the receiving project's translation.

For CMake, register [a portable CTest check](QueryContracts.md#use-a-portable-requirement-on-a-new-build).
The [two-project fixture](../tests/terminal/ctest_query.py) exports the
package from one CMake build, moves it out of reach and checks a renamed
function in a fresh build. The receiving project needs no local target.

## Import a Mapnik specialization

The [Mapnik Source Over method](https://github.com/mapnik/mapnik/blob/83956155128ab61b7292eedd0a623e21dd6d5b2f/deps/agg/include/agg_pixfmt_rgba.h#L842-L858)
uses a class-local `value_type` alias. [Selection](Selection.md) resolves the
alias for each concrete class. The [regression](../tests/terminal/Selection.lean)
checks two element types in one caller and rejects shadowing and unsupported types.

With Clang 22.1.4 and C++20, include the pinned `include` and `deps/agg/include`
directories. For a wrapper named `upstream` that calls
`agg::comp_op_rgba_src_over<agg::rgba8, agg::order_rgba>::blend_pix`,
inspect the translation with
`theseus start --target upstream --function upstream --preview --json`.
Check the channel indices, shift and mask against the original header.

To check the method contract, select the static method itself. The extra
wrapper call would change the execution and private slot count. The
[optional integration test](../tests/terminal/mapnik.py) uses a local
`mapnik-proof` fixture with the pinned headers, `source/instantiate.cpp`,
and the `evidence` directory. Run it from this repository with Clang 22
and GNU coreutils on PATH. Use `--replay` only with reviewed Lean sources.

```sh
lake build theseus Theseus.SDK Theseus.Logic.Arguments Theseus.Logic.SegmentSound Theseus.KernelEq
python3 -B tests/terminal/mapnik.py ../mapnik-proof
python3 -B tests/terminal/mapnik.py ../mapnik-proof --op src_over --replay
```

The integration test compares twelve scalar RGBA8 methods with their
separately specialized C++ bodies. The comparison ignores the source
digest, source locations, mangled function name and formatting. It retains
the operations, types, casts, binding identities and control flow. Each
direct translation uses the original header. The specialized bodies serve
only as comparison data. This check can detect a translation difference
but cannot prove that Clang or the Theseus frontend is correct.

For Source Over, the theorem starts at invocation with valid premultiplied RGBA8 pixels, four
writable destination bytes and coverage 255. It bounds the maximum
channel error against the once-rounded reference by one unit and
exhibits an attaining pair. Dispatch, SIMD, partial coverage and compiled
machine code are outside this statement. Omit `--op src_over` to run
the proof check on all twelve. The script creates disposable test locks.
For an application, keep the reviewed digest separately.

## A regression that disproves a contract

Run [the regression](../tests/terminal/regression.py) from the repository
against a built or installed CLI.

```sh
python3 -B tests/terminal/regression.py .lake/build/bin/theseus
```

The test locks the generated lower-bound statement, changes
`data[mid] < key` to `data[mid] <= key` in a temporary checkout of
`search.cpp` and checks for a stale translation. A second target
identifies the changed expression by comparing the two source receipts.
Its generated spec must match the original byte for byte before the test
names that proposition `Expected` and asks Lean to prove `¬ Expected p`.
This second target has its own lock.

The [proof](../tests/terminal/Regression.lean.in) constructs a call on
`[2, 2]` at key 2, supplies all the agreed preconditions and checks
an actual execution of the changed program in the model. The observed
return is 2. Every run of a correct implementation has to reach the
return state for 0. Extending the trace by repeating its final state
gives a run that contradicts that obligation. The test independently
replays the refutation, restores the original source, checks the old
lock byte for byte and replays the positive theorem against its digest.
The fixture supplies the counterexample. A proof timeout or open goal
alone would leave the question unresolved.

## Automatic counterexample discovery

The [installed CLI test](../tests/terminal/counterexample.py) reorders
the parameters to key, pointer, length. It locks the lower-bound contract
once, then varies the implementation in place. Each invocation checks
that all original target files and the project configuration survive
byte for byte. The search evaluates the imported C++ in the Lean model.
The kernel checks the result independently of the search procedure.

| Change | List and key | Expected | Observed |
| --- | --- | --- | --- |
| Replace `<` with `<=` | `[0]`, 0 | 0 | 1 |
| Replace `<` with `>` using alphabet `[-3,4]` | `[-3]`, 4 | 1 | 0 |
| Return `lo + 1` | `[]`, 0 | 0 | 1 |

These three examples are shortest by list length. The empty input
never enters the search loop, so neither comparison change affects it.
Reversing the operands and comparison together, editing a separate
function and dividing by zero all leave the search inconclusive.
Faults require a different refutation argument from unequal normal
returns. An empty result cannot establish equivalence.

The [archive test](../tests/terminal/refutation.py) changes `++count` to
`--count` in a different query. On `[-7]` with key −7, the model returns
−1 instead of 1. The [exported statement](QueryContracts.md#keep-the-proof-with-a-review)
binds both numbers and the input. The live check requires the changed
source. The archived proof can be replayed after restoring the original.

The [CI test](../tests/terminal/check_change.py) leaves a syntax error
in the author's proof. The checker reconstructs the original proof script
from the spec and verifies the count after an unrelated edit. Changing
equality to inequality instead yields an inconclusive search at length
zero and a checked refutation at length one. Only the positive result
permits the CI job to pass.

The [example test](../tests/terminal/shrink.py) deletes the original
examples file after locking. The default `counterexample` search misses a change that
only affects key 42. [Searching the reviewed examples](QueryContracts.md#shrink-a-reviewed-example)
reduces a five-element case to one element and checks the smaller claim.

## Learn an operation from event sequences

A single-element example cannot distinguish first-match position from
distance since the last match. Keep the key fixed and reverse a mixed
pair. To distinguish a count from a longest run, use a hit, a miss and
another hit. The [interview regression](../tests/terminal/infer_scan.py)
compares all combinations of five scan operations and up to 465 filters
with an independent Python implementation. It checks every answer
group in the proposed question.

The [search test](../tests/terminal/search.py) covers a short-circuit
guard, a resettable counter and an exclusive endpoint. It packs the
endpoint query, changes `i + 1` to `i`, replays a refutation and compiles
the native regression. The [longest-run test](../tests/terminal/longest_run.py)
drops the reset between runs. The resulting count still passes every
input of length at most two. The reviewed predicate supplies a
three-element counterexample. A second check passes the inferred
arguments directly to the [CMake example](../examples/terminal/streaks).

## Beyond the eight named queries

The [sensor example](../tests/terminal/count_where.py) counts readings
between zero and the caller's limit. Negative values encode errors.
Counting every value below the limit would accept errors, and counting
only positive readings would drop zero. State the two comparisons with
[`--count-where`](QueryContracts.md#count-elements-matching-a-predicate).
The explicit filter retains the same caller construction and frame.
The proof uses the existing count invariant with no edits to the script.
Review the generated conjunction, especially its boundary values.

The default interview distinguishes exactly eight named contracts.
For a count with an unknown predicate, [supply the allowed thresholds](QueryContracts.md#infer-a-count-filter-from-requirements).
The [inference test](../tests/terminal/infer_count.py) starts with 78
filters over zero and the key. Five examples isolate the inclusive range.
It passes the resulting arguments to the generator and checks the full
theorem on the C++ loop. Only typed operators, the key and integer
literals enter the generated Lean. The regression
checker reads the normalized comparisons and regenerates the complete
spec, including the objective and sample theorems, before accepting it.

After an edit to a threshold, [probe the reviewed boundaries](QueryContracts.md#probe-the-thresholds-in-the-reviewed-spec).
The [boundary test](../tests/terminal/boundary_search.py) locks a filter
without examples. Replacing `>= 42` with `> 42` passes all 363 default
probes of `counterexample`. The threshold search finds and proves the mismatch at 42.

The [automatic search test](../tests/terminal/auto_search.py) runs
`check-change` without choosing a strategy. A reviewed case at 50 passes
while the boundary at 42 fails. A different edit only affects the empty
list, so the search has to continue beyond all the singleton probes.
Both failures require a replayed theorem. The same command on the
restored code with an invalid proof must remain inconclusive.

## Reuse the counterexample in C++

The [CLI regression test](../tests/terminal/counterexample.py) compiles
the [generated predicate](QueryContracts.md#add-the-failing-case-to-a-c-suite)
against both trusted fixture bodies. It passes on the baseline and
fails on each of the three edits, including the empty slice. The native
test uses explicit return codes under `-DNDEBUG`. Neither the search
nor the kernel proof depends on a native execution.
