---
name: theseus-verify
description: Specify a C++ function in Lean with the Theseus SDK, prove or refute its contract, repair an open proof, or independently replay archived query evidence. Use for Theseus verification in CMake projects and review of Theseus proof artifacts.
---

# Verify C++ with Theseus

Use the installed `theseus` on PATH. The matching SDK has a `docs/` directory
next to `bin/`. Use `theseus help` for flags. Request `--json` for results,
capture stdout even on nonzero exit, and check both status and exit code.
Use trusted inputs. Building projects and elaborating Lean can execute code.

## Select the right starting point

- For existing evidence alone, go to **Replay an archive**.
- For a reviewed requirement with a separately approved digest, go to
  **Check a change**. Preserve that baseline before regenerating anything.
- For a new spec, state the intended domain, return and effects from
  requirements independently of the implementation. Keep any uncertainty
  about endpoints, sorting or empty inputs explicit.

For a new array task, `theseus catalog --json` lists the named contracts
without opening a project. Read each candidate's `domain`, `objective`
and `profile`. Pass its `arguments` to `spec` or `start --preview`. To
infer the selector independently, use its `interview` flag and examples
from the requirement. The supplied `suggestedExamples` illustrate the
candidate's own predictions.

For a codebase without a chosen function, run `theseus catalog --project --json`.
Inspect `complete`, errors in `units` and ranked `tasks`. Check each selected
`entryIndex` against the intended build, including macro variants. Use the
suggested `target` per task. Preserve `--expect-build` through preview and
registration. If stale, rescan and review the new build.

When examples are available, add `--examples FILE` to `catalog --project`.
Use `after` for a mutable buffer and `key` for an extra scalar. On ambiguity
answer `requirement.question` before retrying. For a unique requirement,
run a matching task's `trialArgv` directly, without shell interpolation.
To try multiple candidates, use `catalog --project --examples FILE --try N --json`.
Check `attempted`, `checked` and individual `trial.status` values. The scan
can succeed with zero checked proofs. Inspect the statement with `trialArgv`
before registering a result. A failed trial does not establish a counterexample.

For a specific file, use `theseus catalog --tu FILE --json`
to find supported definitions without registering a target. Check
`entry`, `signature` and `roles`. Run the row's `argv` as an argument
vector, answer from independent requirements and append its
`previewArguments` to `theseus start --target NAME --examples FILE --json`.
Here `supported` means the planner found a layout. Add `--check` to a preview
to try the generated proof before registration. Require `check.status` to be
`checked` for a successful trial. Remove both `--preview` and `--check` to
register after review. Lock and verify separately.
For unsupported rows, read `reason` and `message` before trying a manual spec.

## Make the first statement reviewable

Use the application's actual Clang 22 compilation database. For a fresh
CMake build export it with `-DCMAKE_EXPORT_COMPILE_COMMANDS=ON`, preserving
the project's flags, defines and include paths. Run from the project root.
Use `theseus doctor --json` for missing dependencies. Pass
`--compile-commands PATH`, `--tu FILE` and `--entry INDEX` as needed.
When several agents share a project, use a separate `start --target NAME`
per job. Keep passing that name to `check`, `session`, `lock` and verification
commands. An explicit, pinned target stays live when a sibling is added.

For a writable int array, [preview an in-place contract](../../docs/Terminal.md#verify-an-in-place-transformation)
using `start --transform NAME`. Choose `reverse`, `sort-012` (only zeros,
ones and twos), `delay`, `rotate-left`, `rectify`, `number-rows`, `reflect`,
an adjacent operation, a scalar update, a stable filter or an unordered
partition. For adjacent pairs use `pair-min` or `pair-max` to preserve the
last value. Use `mark-rise`, `mark-fall`, `mark-change` or `mark-equal` for
flags with a trailing zero. Include a tie and check that pairs use the
original inputs. For flags, inspect `missingComparisons` even on a unique
match. Review `effectExample` to cover a missing rise, tie or fall.
`countContract` names the related pair count. For scalar void
updates choose `zero-prefix`, `zero-suffix`, `index-prefix`, `index-suffix`,
`zero-key`, `fill`, `classify`, `clamp-min` or `clamp-max`. Filters
`remove-key`, `keep-key`, `keep-lt`, `keep-le`, `keep-gt` and `keep-ge`
preserve the original suffix. For partitions use `partition-` followed by
`lt`, `le`, `gt`, `ge`, `eq` or `ne`. For selection from examples, run
`theseus spec --infer-transform --json`. In an existing build add
`--function SIGNATURE` to narrow by signature and inspect `source.roles`
without creating files. For a unique choice pass `previewArguments`
as individual arguments to `theseus start --target NAME --json`.
Answer from the requirement with
the full buffer before and after the call. Choose `question.inputs` by
presence of a scalar and `returnsBoundary`. Copy its `xs` and optional
`key`. Use a JSON array of rows such as
`{"xs":[1,0,2,1],"key":1,"after":[0,2,2,1],"expected":2}` for a filter or
`{"xs":[1,3,4],"key":2,"after":[2,3,4],"expected":null}` for a floor.
A void return always uses null. Include `key` for any extra scalar. Inspect
`modifies` and the preservation condition on final values. For an
`outside_frame` rejection, check which original cell had to be preserved.
When `unchangedAllowed` is true, the examples allow leaving the buffer
unchanged. Compare `effectExample` against the requirement and include it
only if its expected result is intended.
Pass `--infer-transform --examples FILE`
to `spec`, then `start --preview` or `generate`. Check the argument roles,
allocated range even at length zero, slot budget and permitted writes.
Mutable loops can use `while` or `for`, including `for (int i = 0; i < n; i++)`.
Count the loop variable in the slot budget. Check for unsupported `break`,
`continue` or uses of the old value in a postfix update.
Review the statement, lock and run
`verify --expect-lock DIGEST` for the library profile. If the requirement
calls for semantic `trust`, report that the generated proof has a different
boundary.

For any of the 34 transformations, before refreshing a changed import run
`theseus refute-transform --target NAME --expect-lock DIGEST --out NEW_DIR --json`.
If the reviewed statement contains examples, add `--from-examples` to
check those exact inputs. Use `origin.sample` to identify the row.
For an independent search try `--from-boundaries` alone. Use
`origin.boundary` to look up the input in the contract's `boundaryExamples`.
On `counterexample`, inspect `witness.kind` and save `regression_cpp`. A
`multiplicity` witness counts `value` in the partition after one call.
`cell` lists every permitted value at `index`. For a scalar void call,
`region` says whether it should remain unchanged (`preserved`) or follow
the update (`updated`). `boundary` checks the return.
Replay with `verify --target NAME --bundle NEW_DIR --expect-lock REFUTATION_DIGEST`
using `refutationLock`. This verifies a negative library claim. An
`inconclusive` search cannot establish correctness.

For a read-only int array and length, try `theseus spec --infer-slice --json`
to select among 46 pair, order, run, extremum and contiguous sum contracts. Follow
`question.xs` for up to four answers or label `batchInputs` in one pass.
Use an independent requirement for each `{"xs":[1,2,3],"expected":2}`
row. Keep the rows in a JSON array. Pass `--infer-slice --examples FILE`
to `start --preview` or `generate`. On `ambiguous_contract`, answer the
next question. Review the chosen contract even when only one matches.

For a minimum or maximum contiguous sum, `--infer-subarray` on `spec`,
`start` or `generate` uses up to two inputs. Check whether an empty
interval may win. On `[-3,-1]` the maximum is 0 if allowed and −1 if a
nonempty interval is required. Review signed overflow after each restart.
Read `Audit.attained`, `Audit.optimal` and `Audit.safe` in the generated proof.
Use `sumIntervals` to show a winning or overflowing interval for an example.
The end index is exclusive. Refutations include `sumInterval`.

If a scalar accompanies the pointer and length, `theseus spec --infer-keyed --json`
asks at most three questions across 46 contracts. Add `expected` to each
`{xs,key}` object from `batchInputs`. Pass the array using `--infer-keyed
--examples FILE` on `spec`, `start` or `generate`. Check `keyRole`. A fixed
`comparison`, a `previous` reading, a prior `record`, a window `width` and a fold
`seed` all use the same C++ parameter slot. Use `null` on an excluded call only when the
requirement implies that restriction.

For the first crossing of a cumulative threshold, use `--infer-crossing`.
Distinguish hitting exactly (`prefix-eq`) from meeting or exceeding a
threshold (`prefix-ge`). Check the comparison after each addition, the first index on a hit and
−1 on a miss. Exclude an overflowing addition through the first hit only.
Use `Audit.first` for minimality and `Audit.appendCall` to extend a hit
to a longer input. See [the threshold example](../../docs/QueryContracts.md#stop-at-the-first-threshold-crossing).

For summed absolute differences, use `--infer-distance`. On `[-2,0]`
from 1, 4 selects `sum-abs-deviation` against the fixed target and 5
selects `total-variation` from the preceding reading. Check
`Audit.batches` for the starting value of the next batch. Look for
overflow in either subtraction or addition. With bounded readings,
`Audit.boundedCall` needs a bound on length times the reading range.
See [the motion example](../../docs/QueryContracts.md#measure-motion-or-deviation-from-a-target).

For the [first matching window](../../docs/QueryContracts.md#find-the-first-matching-window),
use `--infer-window-first`. Check that `key` is the positive width,
the full sum is compared with zero and the answer is the earliest
start or −1. Check the outgoing subtraction separately from the incoming
addition. Arithmetic after a hit is irrelevant. Inspect `Audit.first`
and `Audit.appendCall` for minimality and stability under extension.

For a minimum or maximum over fixed-width windows, try `--infer-window`. On
`[0,-1,0,4,0]` with width 2, the four sums are −1, −1, 4, 4.
Returning −1 or 4 selects the minimum or maximum sum. Returning 0, 1,
2 or 3 selects the first minimum, last minimum, first maximum or last
maximum start respectively. Check `Audit.optimal` for the tie rule.
A safe short input gives 0 for sums and −1 for starts. Require a positive
width. Inspect `windows` and `exclusions` for overflow during
initialization, subtraction of the outgoing item or addition of the new
one. Given a range for every reading, use `Audit.boundedCall` to prove
the call with two width-times-bound checks.
See [the C++ example](../../docs/QueryContracts.md#find-the-best-fixed-width-sum).

For the largest rise or drop across time, try `--infer-excursion`.
The previous reading and `[2]` give four answers when the key is −1.
Returning 3 means `max-rise`, 0 means `max-drop`, −1 means `balance-min`
and 1 means `balance-max`. In `orderedPairs` the opening key is reading
zero. Both endpoints are inclusive. Inspect `Audit.orderedPairN` and
`Audit.optimal` after checking the proof. For a requirement expressed in
changes, use `Audit.changeCall` to prove the C++ call on reconstructed
readings. Discharge `Audit.changeDomain` for the length, every cumulative
reading including the key, and the best change. The conversion itself
uses mathematical integers. See [the worked example](../../docs/QueryContracts.md#prove-a-requirement-stated-in-changes).

For an array query returning int with a const int pointer, length and key,
choose the contract from intent. The default interview covers `count-equal`,
`count-ne`, `count-lt`, `count-le`, `count-gt`, `count-ge`, `lower-bound`
and `upper-bound`. The two searches require sorted input. A conjunction
such as `--count-where '[[">=",0],["<=","key"]]'` counts an inclusive range.
For unsorted data, pass the same comparisons with `--find-where` for
the first matching index or `--since-last-where` for the number of
trailing misses. Both return the length when no element matches.
For a guard like `i < n && (p[i] < key || p[i] > 5)`, describe the hit
with `--find-where '[[">=","key"],["<=",5]]'`. Include an endpoint
such as `[5]` with key 4 and expected index 0 in the examples.
Use the same contract for a loop over `i < n` that starts its body
with `if (p[i] >= key && p[i] <= 5) break;` and returns the cursor.
For `-5 <= p[i] && p[i] <= key`, include `-5` in the literal list
passed to `--infer-scan` or `--infer-sum`. Test both −6 and −5.
`--last-end-where` returns one past the last hit or zero on a miss.
For a maximum uninterrupted streak use `--longest-run-where`. Check
two hits separated by a miss. The longest run is 1 and the count is 2.
Use `--infer-run '[0]'` for prefix length, suffix length, longest run
or total count. For a miss, two hits, a miss and a hit, the respective
answers are 0, 1, 2 and 3. `--prefix-where` and `--suffix-where` take
the predicate of a valid entry. Try the four implementations in the
SDK with `--examples examples/terminal/streaks/singletons.json`.

For integer flags, use `--infer-flag '[5]'` with examples. Ask whether
empty input should return 0 (`--any-where`) or 1 (`--all-where`).
Include a hit and a miss in one input, and a repeated hit in another.
A count returns 2 on two hits. A flag returns 1. The function may
return a local flag or exit on the first decisive element.
For a leading `if (hit) return i;` and fallback `return n;`, use
`--find-where`. For `return -1;` on exhaustion, use `--index-where`.
Try `--infer-search '[0]'` with examples to infer both the filter and
the fallback. Include an empty input, a late hit and a duplicate.
A miss returning −1 is an admitted call. Keep `null` for excluded inputs.
With a −1 fallback, use `--infer-index '[0]'` to choose between the
first and last hit. A forward loop that starts with `int last = -1;`
and overwrites `last = i;` on each hit suggests `--last-index-where`.
Check two matching values. Returning 0 selects the first and 1 the last.
See `examples/terminal/lookup` in the SDK for both implementations.
A leading `if (hit) return 1;` and fallback 0 suggest
`--any-where`. For `--all-where`, return 0 on the first miss and 1
on exhaustion. Review the branch and fallback separately.

For just a pointer and length, a literal filter such as
`--find-where '[["<",0]]'` works without a key. Confirm the two roles
in declaration order. A comparison with `"key"` requires a third parameter.

If the result might be an index, count, integer flag or longest run,
start with `theseus spec --infer-neighbors --json`. Follow `question.xs`
to select among 36 contracts in at most four examples. After
`[0,0,0]`, `[0,1,2]` and `[2,1,0]`, a final question can be empty or
use a mixed triple. Review `arguments` before using them with `start --preview`.

For the first matching pair, use `theseus spec --infer-adjacent --json`.
Supply examples with `xs` and `expected`. On `[2,2,1]`, a drop starts
at index 1 (`adjacent-fall`) and ends the sorted prefix at index 2
(`sorted-until`). A miss returns the length, including 0 on empty input
and 1 on a singleton. Check the cursor starts at one, both reads follow
the bound and the fallback returns the length. See the SDK project
`examples/terminal/adjacent`.

For a 0/1 order check use `theseus spec --infer-order --json`. Ask
about empty input first. Use 1 for a requirement on every pair and 0
for one requiring some pair. `is-sorted` accepts ties. Its generated
`Audit.checkOrder` relates the return to `xs.Pairwise (· ≤ ·)`.
For a failing sample, read `firstViolations` to locate the first offending
pair. Open the named lemma and `Audit.sortedPrefix` in the checked proof.
For an inconsistent example, inspect `predictions[].firstViolation`.
On refutation, use the top-level `firstViolation` when present.
On `[1,2,1]`, `has-repeat` returns 0 because only adjacent pairs count.

To count pairs within a batch, use `theseus spec --infer-pair-count --json`.
On `[1,2,3]` there are two rises. On a singleton the count is zero.
Confirm that both operands come from the slice and that the loop
starts at index 1. See `pair_rises` and `pair_repeats` in the adjacent example.

To measure the longest contiguous interval, use
`theseus spec --infer-pair-run --json`. On `[3,1,2,2]` the sorted prefix
has length 1, the nondecreasing pair count is 2 and the longest
nondecreasing run has length 3. Read `longestIntervals` to locate the
leftmost maximum and check its named lemma and `Audit.contiguous`.
For an inconsistent example inspect `predictions[].longestInterval`.
See `longest_nondecreasing` for initialization before any predecessor read.

To distinguish a final sum from a running peak or low, use
`theseus spec --infer-balance --json`. From −2, the changes `[5,-4]`
end at −1, reach 3 and never fall below −2. Include the initial
balance even for an empty batch. Review intermediate overflow
exclusions and the `Audit.attained` and `Audit.optimal` proofs.

For new records, use `theseus spec --infer-records --json`. The initial
record is `key`. Check whether a tie counts. With key 0, `[4,1,2,4]` has
one new high, two highs including ties, three rises and four values above
zero. Inspect `Audit.recordAt` for comparison with all earlier readings
and `Audit.recordBatches` when processing multiple batches.

When the caller supplies the previous reading for the first element, use
`theseus spec --infer-transition --json`. Here `key` is the predecessor
of the first element. On `[1,1]` with key 0, `count-rises` returns 1
and `count-gt` returns 2. Confirm that the loop saves the current reading
on both paths. See the SDK project `examples/terminal/transitions`.

If a minimum or maximum might be a value or a position, use
`theseus spec --infer-extremum --json`. On `[-2,4,-2,4]` the values
are −2 and 4, outside the four possible indices. For `min-value` and
`max-value`, check that the caller guarantees nonempty input before
the first read. Record empty input with `expected: null` and check
`Audit.emptyExcluded` and `Audit.atIndex`.

For the position of a minimum or maximum, use
`theseus spec --infer-arg-extremum --json`. Ask which index wins on
`[0,1,0,1]`. Empty input returns the end position zero. Check
`Audit.extremal` for the nonempty bound, optimality and tie rule.
See the SDK project `examples/terminal/extrema`.

If the caller supplies a signed initial accumulator, try
`theseus spec --infer-fold --examples cases.json --json`. For `[-2]`
with seed 3, the minimum is −2, the maximum is 3, the sum is 1 and
the product is −6.
Use the caller's intended answer. Pass the returned `arguments` to
`start --preview` and review the domain.

For a signed minimum or maximum with an initial value, select
`--contract seeded-min` or `--contract seeded-max` explicitly. The `key`
is the seed. It competes with every element and is the empty result.
Confirm that the seed and all elements fit signed 32-bit integers. Test
negative answers and a case where the winner precedes a smaller value
for maximum or a larger value for minimum.

For the signed total of only matching inputs, use `--sum-where`.
The initial value is zero. The key is an operand of the filter.
Try `spec --infer-sum '[5]' --examples cases.json --json` to infer a
filter from signed totals. Matching zero and skipping zero can give
identical totals. Review any `int32Aliases` before choosing a spelling.

For an ordered sum starting at `key`, use `--contract seeded-sum`.
Check every partial sum. With seed 2147483647, `[1,-1]` must have
`expected: null` and `[-1,1]` must return 2147483647. If the caller
requires wrapping or saturation, this contract does not cover it.

For `--contract seeded-product`, each partial product must fit too.
With seed −2147483648, `[-1,0]` is excluded and `[0,-1]` returns 0.

Check `exclusions[].overflow` for the first failing step. If a numeric
example conflicts with the domain, look at `predictions[].overflow`.
Keep `exactResult` as a decimal string. Confirm whether the caller
allows that exclusion before accepting the contract.

When examples clarify the requirement, use a JSON array of records such
as `{"xs":[1,1],"key":1,"expected":2}`. A null expectation excludes the
input. Try `theseus spec --examples cases.json --json`. For an unknown
count predicate, add `--infer-count '[0,42]'` with the relevant constants.
When the operation is open, start with `--infer-where '[0,42]'` and
the relevant thresholds. This compares all twelve filtered operations,
including signed indices and sums. Review `domain`, `objective` and
any exclusions. Try the four answers in `examples/terminal/lookup/intent.json`
with `--infer-where '[0]'`. Use `--infer-scan` for the narrower choice of
count, first hit, last endpoint, distance from last hit or longest run.
Include mixed pairs in both orders. First index and trailing misses
agree on every singleton. Answer questions from the requirement. A unique filter
is unique within the proposed grammar. Check its meaning before using
the returned arguments. If the question is null, inspect `int32Aliases`
for a proposed spelling. Confirm it against the entire Lean domain.
For explicit filters, `coverage.accepted` is a
zero-based index into `suggestedExamples`. Zero selects the first row.
A null index means the probe did not find a passing example.

```sh
theseus start --target hits --tu query.cpp --function hits --contract count-equal --preview --json
```

Inspect the selected signature, flags, roles and private slots. Read the
full `spec`, especially `allowed`, `objective`, `callReady`, preserved
memory and `Claim`. Check empty inputs, duplicates and equality boundaries
where applicable. For a new target drop `--preview`, compare the generated
`verification/hits/Spec.lean` with the reviewed draft, then lock the
reviewed agreement. Use explicit target names in shared projects.

When a draft replaces a generated spec, run `theseus diff-query --before
Spec.lean --after proposed.lean --json` on both full files. Preserve exact
newlines when extracting a preview with `jq -ej '.spec | strings'`.
Inspect domain and return witnesses, argument roles, slots and conflicting
examples even if the proposed proof succeeds. Only `query_unchanged` exits
0. This comparison does not certify an implementation.

```sh
theseus lock --target hits --json
# DIGEST is the independently retained approved lock.
theseus trust --target hits --expect-lock "$DIGEST" --json
```

For a custom claim, omit the contract and edit the generated draft.
Check `Spec.lean` for placeholders. Work in `Proof.lean`, keeping
`Imported.lean` generated. Use `check`, `goals`, `explain ID`,
`suggest ID` or `session` for feedback. Consult SDK `docs/TerminalProof.md`
for manual proofs. Automatic query reuse requires the exact generated spec.

## Check a change

Before refreshing the import, run the first command for a registered
target. To take the agreed requirement elsewhere, export it once with
the second command. In the receiving project, use the last two commands.

```sh
theseus check-change --target hits --expect-lock "$DIGEST" --out evidence/local --json
theseus pack-query --target hits --expect-lock "$DIGEST" --out hits.query.json --json
# QUERY points to the package or the original reviewed target directory.
theseus match-query --tu query.cpp --from-query "$QUERY" --expect-lock "$DIGEST" --json
theseus check-query --function hits --tu query.cpp --from-query "$QUERY" --expect-lock "$DIGEST" --out evidence/hits --json
```

Matching checks layout only. Inspect the signature, then pass the chosen
`argv` directly to a subprocess with the trusted SDK. Use a fresh `--out`
directory for each saved result. The package contains paths and build data.

- On `verified`, check the selected translation, the original `reviewedLock`
  and the result's `lock`. The two digests can coincide when checking the
  original implementation unchanged. Require `boundary.profile = semantic` and
  `trust.replay = empty-kernel` for a semantic proof.
- On `refuted` (exit 1), require the same replay. Report `witness` and
  save `regression_cpp` when a native test is useful. Direct
  `counterexample` reports a found witness as `counterexample` with
  exit 0 and `refutationLock`.
- On `inconclusive` (exit 2), a bounded search leaves the query open.
  For both change checks, copy `proofAttempt.script` when present, edit
  against `proofAttempt.diagnostics`, and retry with `--proof proposal.lean`
  or `--proofs '["a.lean","b.lean"]'` for up to eight separate proposals.
  Review `proofAttempts` and `selectedProof`. Keep the spec fixed.
- On `stale`, compare the approved files, tools and build. Replacing the
  digest to silence drift loses the original agreement. For other errors,
  inspect the diagnostic before drawing a conclusion about behavior.

## Integrate with CTest

To keep the source tree untouched, use a separate build and the SDK
include. For a top-level `project(Metrics)` with no existing include hook,
keep the application's flags and configure with

```sh
cmake -S . -B ../contract-build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 \
  -DCMAKE_PROJECT_Metrics_INCLUDE="$SDK/lib/cmake/Theseus/TheseusTests.cmake" \
  -DTHESEUS_QUERY="$QUERY" -DTHESEUS_LOCK="$DIGEST" -DTHESEUS_TU=query.cpp \
  '-DTHESEUS_FUNCTIONS=hits(const int *, int, int)'
ctest --test-dir ../contract-build -L '^theseus$' --no-tests=error --output-on-failure
```

Use CTest 3.20 or newer for `--test-dir`. Supply the actual project name,
installed SDK prefix and packed query.
Separate multiple signatures with semicolons inside one quoted argument.
Check the test list with `ctest --test-dir ../contract-build -N -V`.

For explicit registration, set `CMAKE_PREFIX_PATH` to the SDK and supply
`REVIEWED_LOCK` separately when configuring the build. In the project's
CTest setup, register the exact selected definition.

```cmake
enable_testing()
find_package(Theseus CONFIG REQUIRED)
theseus_check_query(hits FUNCTION "hits(const int *, int, int)"
  QUERY "hits.query.json" LOCK "${REVIEWED_LOCK}" TU "query.cpp"
  COMPILE_COMMANDS "${CMAKE_BINARY_DIR}/compile_commands.json")
```

For an existing registered target, use `theseus_check_change(hits LOCK
"${REVIEWED_LOCK}")` instead. Run `ctest --test-dir build -L '^theseus$'
--no-tests=error --output-on-failure`. Only a positive proof passes.

## Replay an archive

```sh
theseus replay-query --from-query "$QUERY" --expect-lock "$DIGEST" \
  --bundle "$BUNDLE" --expect-bundle-lock "$NEW_DIGEST" --json
```

Use independently approved query and bundle digests. Check `scope` is
`archived-model`, the signature and translation match the intended build,
and the semantic replay checks above pass. Ignore any saved status in
neighboring reports. A valid proof can establish a refutation, which exits 1.
Distinguish the archived model from today's source. Use `check-query`
for the latter. See SDK `docs/QueryContracts.md` and `docs/Trust.md`
for supported shapes, CTest integration and translation assumptions.
