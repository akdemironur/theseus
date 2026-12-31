# Prove a query in a CMake project

## Try a proof and a counterexample in one run

With the [SDK on PATH](Terminal.md#build-the-sdk-once), Python 3 and the
[build tools](Terminal.md), choose a **new** output directory and run

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
python3 "$sdk/examples/terminal/readings/demo.py" my-first-proof
```

The [demo](../examples/terminal/readings/demo.py) builds two small CMake
projects. The requirement is to count sensor readings between zero and
the limit, **including both endpoints**. Negative readings are errors.
Five [examples](../examples/terminal/readings/cases.json) select one of
78 candidate filters. The demo compares the complete preview and generated
spec with [Reviewed.lean](../examples/terminal/readings/Reviewed.lean)
before locking. For your own code, review the full statement and record
the approved digest independently. Examples alone cannot establish intent.

The second project receives the query package and digest. Both functions
fit the layout. Only `inclusive` satisfies the reviewed requirement. At
limit zero, `strict` misses the reading `[0]`. The command succeeds only
after both the proof and refutation replay, and the compiled regression
distinguishes the two bundled implementations.

| Inside `my-first-proof/` | What to inspect |
| --- | --- |
| `report.json` | Both outcomes and the exact failing call |
| `inference.json`, `candidates.json` | Filter choice and runnable commands for the new project |
| `readings.query.json`, `reviewed.lock` | Portable statement and digest from the reference project |
| `verified/`, `refuted/` | Separate translations, Lean statements, proofs and locks |
| `verified.json`, `refuted.json` | CLI results with replay evidence and search diagnostics |
| `application/regression.cpp` | Native check. Run `./my-first-proof/application/regression` again to reproduce the comparison. |

Set `CLANGXX` to the path of `clang++-22` or `clang++` from Clang 22 if
needed. The script builds and executes trusted example code.
The [translation and model assumptions](Trust.md) still apply.

## Infer a slice query

Start here when the requirement describes an integer result for a
read-only array and its length. Run `theseus spec --infer-slice --json`
in any directory. It compares **46 contracts** covering the position of
a pair, a count of pairs, an order flag, a longest contiguous run, a
minimum or maximum value, an extremum index with a tie rule and an
[optimal contiguous sum](#find-the-best-contiguous-sum).

- **Interactive** — answer `question.xs` from the requirement. Append
  `{"xs":[1,2,3],"expected":2}` if the intended answer to the first
  question is 2. Save the array of rows as `cases.json` and repeat
  `theseus spec --infer-slice --examples cases.json --json`. At most
  four answers select a contract when one of these 46 rules is intended.
- **Batch** — give the six arrays in `batchInputs` to an independent
  reference or a domain expert. Store each input with its `expected`
  result in the same format. Six is the smallest fixed batch when each
  array has at most three entries. Add
  cases for empty input, signed extremes and application-specific ties
  to document the intended behavior. Use `null` only for an excluded call.

For example, to return **the last position of the maximum**, the answers
to the six inputs below are 2, 2, 0, 2, 1 and 0. On an empty slice the
end position is zero. Try the full proof with the installed SDK.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/extrema" my-peak
cd my-peak
cat > peak.json <<'JSON'
[{"xs":[0,0,0],"expected":2}, {"xs":[1,2,3],"expected":2},
 {"xs":[-1,-2,-3],"expected":0}, {"xs":[0,0,1],"expected":2},
 {"xs":[0,1,0],"expected":1}, {"xs":[1,0,0],"expected":0},
 {"xs":[],"expected":0}]
JSON
theseus spec --infer-slice --examples peak.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus start --target peak --function argmax_last --infer-slice --examples peak.json --preview
# Review the domain, result, effects and tie policy before continuing.
theseus start --target peak --function argmax_last --infer-slice --examples peak.json
theseus check --target peak
```

The interview selects [`argmax-last`](#locate-a-minimum-or-maximum).
`start` and `generate` accept the same selector. When several contracts
match, both return `ambiguous_contract` and another question without
writing author files. On a unique match they generate the same statement
and proof as the explicit `--contract` in `arguments`. Keep the selected
name or the reviewed lock when repeating the check. A unique match is
relative to the candidate list. The proof checks the translated function
against the selected rule for every admitted input.

## Infer the role of an integer parameter

A third argument might be a fixed threshold, a previous reading,
a prior record, an initial balance or a window width.
`theseus spec --infer-keyed --json` distinguishes **46 contracts in
at most three questions**. For a batch, use all three `{xs,key}`
objects in `batchInputs` and look up the three answers in the table.

- **A** uses `[-10,9,-2,1,6]` with key 2. At width 2 the four sums
  alternate between −1 and 7. Both binary searches exclude this unsorted input.
- **B** uses `[-2,0,0,1]` with key −2. The sorted readings start at the
  key. The negative key excludes every window query.
- **C** uses `[0,1,-1,-2,2]` with key 1. At width 1 each reading is a full
  window. The first sum is zero, the next is positive and the third is negative.

For an interactive interview, answer `question` each time. It starts
with **C** and chooses the next input to minimize `maxRemaining`, the
largest number of candidates any answer could leave. In the repository,
`tests/terminal/Interview.lean` bounds this number by 8, then 3, then 1.
The lower bound in
`tests/terminal/WindowFirstOptimal.lean` shows that no strategy can
always identify the intended contract in two questions. For example,
answer 0 on C, `null` on B and 1 on A to select
[`window-first-ge`](#find-the-first-matching-window).

| Intended result | A | B | C | Contract | `keyRole` |
| --- | ---: | ---: | ---: | --- | --- |
| Count values equal to the key | 0 | 1 | 1 | `count-equal` | `comparison` |
| Count values different from the key | 5 | 3 | 4 | `count-ne` | `comparison` |
| Count values < key | 3 | 0 | 3 | `count-lt` | `comparison` |
| Count values ≤ key | 3 | 1 | 4 | `count-le` | `comparison` |
| Count values > key | 2 | 3 | 1 | `count-gt` | `comparison` |
| Count values ≥ key | 2 | 4 | 2 | `count-ge` | `comparison` |
| First index with value ≥ key on sorted data | `null` | 0 | `null` | `lower-bound` | `comparison` |
| First index with value > key on sorted data | `null` | 1 | `null` | `upper-bound` | `comparison` |
| Count rises since the previous reading | 3 | 2 | 2 | `count-rises` | `previous` |
| Count falls | 2 | 0 | 3 | `count-falls` | `previous` |
| Count repeats | 0 | 2 | 0 | `count-repeats` | `previous` |
| Count changes | 5 | 2 | 5 | `count-changes` | `previous` |
| Count rises and repeats | 3 | 4 | 2 | `count-nondecreasing` | `previous` |
| Count falls and repeats | 2 | 2 | 3 | `count-nonincreasing` | `previous` |
| Largest rise over any ordered pair | 19 | 3 | 4 | `max-rise` | `previous` |
| Largest drop over any ordered pair | 12 | 0 | 3 | `max-drop` | `previous` |
| Total distance from the target | 28 | 7 | 7 | `sum-abs-deviation` | `comparison` |
| Total motion from the previous reading | 50 | 3 | 9 | `total-variation` | `previous` |
| First index with running sum ≥ key | 4 | 0 | 1 | `prefix-ge` | `comparison` |
| First index with running sum > key | 4 | 3 | −1 | `prefix-gt` | `comparison` |
| First index with running sum ≤ key | 0 | 0 | 0 | `prefix-le` | `comparison` |
| First index with running sum < key | 0 | −1 | 0 | `prefix-lt` | `comparison` |
| First index with running sum = key | −1 | 0 | 1 | `prefix-eq` | `comparison` |
| First index with running sum ≠ key | 0 | 3 | 0 | `prefix-ne` | `comparison` |
| Count new highs above the prior record | 1 | 2 | 1 | `record-high` | `record` |
| Count new lows below the prior record | 1 | 0 | 3 | `record-low` | `record` |
| Count new highs and ties | 1 | 4 | 2 | `record-high-or-tie` | `record` |
| Count new lows and ties | 1 | 1 | 3 | `record-low-or-tie` | `record` |
| Minimum including the seed | −10 | −2 | −2 | `seeded-min` | `seed` |
| Maximum including the seed | 9 | 1 | 2 | `seeded-max` | `seed` |
| Add the readings to an initial balance | 6 | −3 | 1 | `seeded-sum` | `seed` |
| Multiply the seed by every reading | 2160 | 0 | 0 | `seeded-product` | `seed` |
| Lowest balance reached | −8 | −4 | −1 | `balance-min` | `seed` |
| Highest balance reached | 6 | −2 | 2 | `balance-max` | `seed` |
| Lowest full window sum | −1 | `null` | −2 | `window-min` | `width` |
| Highest full window sum | 7 | `null` | 2 | `window-max` | `width` |
| First start with lowest sum | 0 | `null` | 3 | `window-argmin-first` | `width` |
| Last start with lowest sum | 2 | `null` | 3 | `window-argmin-last` | `width` |
| First start with highest sum | 1 | `null` | 4 | `window-argmax-first` | `width` |
| Last start with highest sum | 3 | `null` | 4 | `window-argmax-last` | `width` |
| First start with full window sum ≥ 0 | 1 | `null` | 0 | `window-first-ge` | `width` |
| First start with full window sum > 0 | 1 | `null` | 1 | `window-first-gt` | `width` |
| First start with full window sum ≤ 0 | 0 | `null` | 0 | `window-first-le` | `width` |
| First start with full window sum < 0 | 0 | `null` | 2 | `window-first-lt` | `width` |
| First start with full window sum = 0 | −1 | `null` | 0 | `window-first-eq` | `width` |
| First start with full window sum ≠ 0 | 0 | `null` | 1 | `window-first-ne` | `width` |

For example, count a rise on the first reading if it exceeds the
previous reading from the last batch. Compare each later reading
with its immediate predecessor.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/transitions" my-sensor
cd my-sensor
cat > rises.json <<'JSON'
[{"xs":[-10,9,-2,1,6],"key":2,"expected":3},
 {"xs":[-2,0,0,1],"key":-2,"expected":2},
 {"xs":[0,1,-1,-2,2],"key":1,"expected":2}]
JSON
theseus spec --infer-keyed --examples rises.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus start --target sensor --function rises --infer-keyed --examples rises.json --preview
# Review the contract, including the first comparison in the batch.
theseus start --target sensor --function rises --infer-keyed --examples rises.json
theseus check --target sensor
```

Fill in `expected` from an independent requirement. Use `null` for
an excluded call, such as a nonpositive width, unsorted search input
or arithmetic overflow. Keep each answer with its original input and
key when reusing examples across releases. If you saved the previous
40-contract batch, A and B, one more answer on C resolves any new
ambiguity. For instance, `window-argmax-first`, `window-first-ge` and
`window-first-gt` all return 1 on A and exclude B. On C they return
4, 0 and 1 respectively. The default eight-contract interview is unchanged.

## Infer a filtered operation from examples

If you know the required results but have yet to choose an operation,
try `theseus spec --infer-where '[0]' --json`. It asks about inputs
without reading any C++. Give it the literal thresholds in the
requirement, up to four distinct signed 32-bit integers. The key is
always available. Use `'[]'` when only the key matters.

The interview checks one comparison or two joined by AND against
12 possible operations. With the literal zero there are 78 filters
and 936 candidates. With four literals there are 5,580 candidates.

| What the caller wants | Operations in this interview |
| --- | --- |
| Count or total | Count matches, sum matching values from zero |
| A position | First index with length on a miss, first or last index with −1 on a miss, one past the last match, distance from the last match |
| A flag | Any or all |
| A run length | Matching prefix, suffix or longest run |

For example, a sensor log can contain failures after the most recent
valid reading. The caller wants the index of that last valid reading,
with −1 if every reading was invalid. Zero and the limit are both
valid. The following questions come from the CLI. Each answer comes
from the requirement.

| Readings | Limit | Answer | Remaining |
| --- | ---: | ---: | ---: |
| `[-1,0,1,2,3,-1]` | 2 | 3 | 70 |
| `[2,0,2]` | 1 | 1 | 16 |
| `[1,3,1]` | 2 | 2 | 2 |
| `[]` | 0 | −1 | 1 |

Replay the four answers with the [lookup example](../examples/terminal/lookup).
To prove it in a fresh copy of the project, run

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/lookup" ./sensor
cd sensor
theseus spec --infer-where '[0]' --examples intent.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus start --target lookup --function last_valid \
  --last-index-where '[[">=",0],["<=","key"]]' --examples intent.json
theseus check --target lookup
```

An agent should inspect `domain` and `objective`, then pass the unique
result's `arguments` as separate arguments to `start --preview`.
When several candidates fit, inspect `question`. A result of −1 is
an admitted value. An answer of `null` excludes a call. For a
[filtered sum](#try-the-adjustments-example-in-the-sdk), inspect the
first overflowing step in `exclusions` before accepting the domain.

The [signed index interview](#distinguish-the-first-and-last-valid-readings)
starts with more information. Its four answers in `cases.json` still
leave eight candidates under `--infer-where '[0]'`. The CLI keeps that
ambiguity visible. Uniqueness holds only in the selected family.
For a caller-supplied initial accumulator, use `--infer-fold`.
The default eight named contracts, including ordered searches, have
their own interview.

## Start with an existing project

Start with an [installed SDK](Terminal.md#build-the-sdk-once) and a
[Clang 22 compilation database](CompilationDatabase.md). You can try this
without modifying an application. Copy the two input files from
[search](../examples/terminal/search) to a fresh directory and run the
following commands there.

```sh
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
theseus start --target hits --tu search.cpp --function count_equal --contract count-equal --json
theseus check --target hits --json
```

Check the returned `contract`. Its `parameters` and `roles` follow declaration
order. Read `verification/hits/Spec.lean` and compare its `allowed`,
`objective`, `liveInput`, `preservesCaller` and `Claim` with the requirement.
For this example the author requests `xs.count key` for any order, including
the empty list. The private slot count is five. The source determines the
layout and cost. The chosen contract determines the meaning of the result.

For a dry run add `--preview` to `start`. It returns both Lean files
as strings and leaves the project unchanged. Use a new target name for
`start`. If you already ran `init` and `inspect` for this target, run
`theseus generate --target hits --contract count-equal --json` instead.
Omit `--contract` to start a [manual draft](Terminal.md#quickstart).

After reviewing the spec, model and selected source, run

```sh
theseus lock --target hits --json
# Save the reviewed lock digest separately. Substitute it for DIGEST here.
theseus trust --target hits --expect-lock DIGEST --json
```

Require `status: verified`, `boundary.profile: semantic` and
`trust.replay: empty-kernel`. A successful `check` is local feedback.
The lock freezes the statement. Only the final command above checks
the proof independently against the supplied digest. See the
[trust boundary](Trust.md) for translation and toolchain assumptions.

## Catch a change in the requirement before proving it

Keep the reviewed `Spec.lean` and save the proposed draft separately.
If you saved the JSON from a new `start --preview`, extract the spec
without adding a newline. Use a fresh destination for the draft.

```sh
jq -ej '.spec | strings' preview.json > proposed.lean
theseus diff-query --before verification/hits/Spec.lean --after proposed.lean --json
```

This works without a project, Lean installation or compiler on PATH.
The CLI treats both files as data. It reconstructs each generated
statement in full and checks the examples against its operation. A
manual edit outside the supported templates gives `unsupported`. An
example contradicting its own operation gives `inconsistent`.

Only identical generated specs give `query_unchanged` and exit 0.
`query_changed` exits 1 even if the only change is to the examples.
Inspect `changes` and the normalized `before` and `after` records.

| Output | Review question |
| --- | --- |
| `domain`, `domainWitness`, `reverseDomainWitness` | Did the assumptions on order or signed range change? A null prediction means excluded input. |
| `returnComparison`, `returnWitness` | Do the predictors agree on their shared 32-bit inputs? When they differ, what does each return? |
| `exampleConflicts` | Which original examples would now have a different answer or domain membership, even if the draft dropped them? |
| `roles`, `slots`, `slotDelta` | Did parameters switch meaning? How did the number of private blocks and the caller's room requirement change? |

For example, changing `count-lt` to `lower-bound` excludes `[1,0]`
with key 0. The old contract returns 0 and the new one excludes this
input. Changing a count threshold from `>= 42` to `> 42` can change
the count on `[42]` while keeping the domain identical.

When `domain` is `incomparable`, the first witness is admitted only
by the old spec and the reverse witness only by the new one. An
unsorted slice and a key outside the signed 32-bit range separate
a sorted search from a seeded extremum. The latter key is an input
to the mathematical specification only. Never pass it to a C++ call.

`scope: "spec-only"` is a review aid. Return probes use singletons at
and around literal and key boundaries. For an order-sensitive scan, they
also try a hit and a miss at the same key in both orders. Longest-run
comparisons include a hit, a miss and another hit. Only inputs
admitted by both sides can supply a return witness. For example, for
key 0, first equality and counting unequal values agree on every
singleton but return 0 and 1 on `[0,1]`. Neither outcome checks C++ code,
a lock or a Lean proof.

Read `returnComparison` together with `domain`.

- `different` includes a concrete `returnWitness` admitted by both sides.
- `same_on_shared_int32` means the mathematical predictors agree on
  **every list of signed 32-bit elements and every signed 32-bit key
  admitted by both**. The result includes empty lists, duplicates and
  both integer endpoints. A change to sortedness can still exclude calls.
- `unresolved` means the comparison found no witness and has no coverage
  guarantee for that combination of operations.

The coverage arguments are Lean theorems in the repository. The
eight named queries reduce to counts on their own domains. See
`tests/terminal/Interview.lean` and `tests/terminal/FilterCoverage.lean`.
The latter also proves `scan_no_mismatch_iff` for two filters using the
same operation, including the longest run. On a singleton, matching and
missing give distinct results for each operation. Agreement on the
comparison boundaries implies the predicates select the same elements,
which preserves the result at every list length. For two flag queries,
`flag_no_mismatch_iff` proves that the singleton probes plus one empty
input also cover a change between `any` and `all`.

These theorems do not establish the correctness of file parsing, C++
translation, arbitrary predicates or behavior outside that numeric
range. Even when the counts agree, the caller's memory requirements,
argument order or recorded examples can differ.

## Reuse a reviewed query in another project

Suppose a new implementation named `hits` must satisfy the `count-equal`
requirement above. In the original project, set `DIGEST` to the reviewed
lock digest and export a single file.

```sh
theseus pack-query --target hits --expect-lock "$DIGEST" --out counts.query.json --json
```

Choose a new path. The `theseus.query/v1` file contains the reviewed lock
with its spec, the original Lean translation and the source receipt.
Review the contents before sharing. They include source expressions,
absolute paths and build arguments. The author's proof is excluded.
Keep the approved digest separately. Only use archives and digests from
a trusted source, since statement review compiles Lean.

In the new project, configure its own compilation database with the
same SDK. Set `QUERY` to the transferred file and `DIGEST` to the
original reviewed digest. You can also set `QUERY` to a directory
containing `contract.lock.json`, `source.json`, `Imported.lean` and
`Spec.lean`. The original checkout and build can be offline.
Select the new definition explicitly. If you need the exact signature,
inspect the candidates first.

### Find functions that fit the query

```sh
theseus match-query --tu search.cpp --from-query "$QUERY" --expect-lock "$DIGEST" --json
```

This reads a single translation unit, including concrete definitions
from project headers. Use `--compile-commands PATH` and `--entry INDEX`
to disambiguate build configurations. No registered target is needed.
The response gives the reviewed `expected` layout, a `compatible` count
and `candidates` with signatures and source locations.

| Candidate reason | What to do |
| --- | --- |
| `compatible` | The local definition regenerates the exact statement. Check that the signature is the one you intended, then use `argv` to run `check-query`. |
| `layout` | Inspect `contract.roles`, `contract.slots`, `rolesDiffer` and `slotsDiffer`. An automatic transfer would change the statement. |
| `unsupported` | Read `message` for a signature, selection, translation or planning problem. |

For automation, pass the chosen `argv` directly to a subprocess with
the trusted SDK on `PATH`. It includes the database, entry index, source,
signature, archive, digest and `--json`. The follow-up check reads the
current build again. Inspect that selection before accepting the result.

A count of equal values and a count of unequal values can have identical
layouts. Both can match. `status: "candidates"` is a discovery result,
including when zero definitions fit. Only the following verification
step can prove or refute the reviewed requirement.

### Check a fresh checkout without registering a target

For a CI job with a Clang compilation database, run one command in the
new project. No `init`, `start`, `lock` or local project files are required.

```sh
theseus check-query --function hits --tu search.cpp \
  --from-query "$QUERY" --expect-lock "$DIGEST" --out evidence/hits --json
```

The command uses a temporary configuration and ignores any existing
`.theseus` and `verification` directories. Omit `--out` to leave no
evidence directory. Specify `--compile-commands PATH` or `--entry INDEX`
when the local build has multiple choices. The selected declaration must
support the exact argument roles and private slot budget of the reviewed
query. A mismatched layout stops the check before proving anything.

`selectionMode: "local"` means the job chose a new implementation.
Compare the local `signature`, `file`, `entry` and `translation` with
the intended build. `originalSelection` and `originalTranslation` identify
the producer of the requirement. The digest pins the original agreement.
The new proof covers the local translation, with its own build flags.
To enforce continuity of the same build entry, use `check-change`.

The [proof and search rules](#check-a-change-in-ci) apply here too.
Only `verified` passes CI. A `refuted` answer carries a replayed witness
and C++ regression predicate. The new `lock` identifies the resulting
proof or refutation. Use [replay-query](#check-archived-evidence-against-a-reviewed-query)
for an archived bundle. If the outcome is inconclusive, edit the
[returned proof script](#try-an-agent-proof-in-a-separate-file) and try
`check-query` again with `--proof FILE`.

### Check archived evidence against a reviewed query

Suppose a teammate sends a proof directory after a build has disappeared.
With the matching SDK, the original query and two independently approved
digests, run the following in any directory. Both the package and proof
must come from trusted sources. Lean elaboration can perform I/O.

```sh
theseus replay-query --from-query "$QUERY" --expect-lock "$DIGEST" \
  --bundle evidence/hits --expect-bundle-lock "$BUNDLE_DIGEST" --json
```

Use the original **query** digest for `DIGEST`. For `BUNDLE_DIGEST`, use
the **new statement** digest from the reviewed run, returned as `lock`
by `check-query` or `check-change`, or as `refutationLock` by
`counterexample`. Keep each approval separately from the files being
checked. The lock binds the translation and statement. A replacement
proof must still prove that same statement.

| Result | Exit | Meaning for the archived model |
| --- | --- | --- |
| `verified` | 0 | The full reviewed spec is identical and its universal theorem replayed. |
| `refuted` | 1 | A replayed theorem contradicts this query and establishes the returned witness. |
| Any other status | Nonzero | No certified outcome. Inspect the error before using the bundle. |

The checker verifies both locks and source receipts. For a refutation it
reads the four literals from the locked Lean statement and regenerates
the **entire** negative statement using the original spec and digest.
It returns `witness` and `regression_cpp` only after independent replay.
Previous JSON reports and project object files are ignored.

Require `scope: "archived-model"`, `boundary.profile: "semantic"` and
`trust.replay: "empty-kernel"`. Check `signature` and `translation`
against the intended build. Replay does not consult a local CMake
project or establish that any current source matches the archived model.
Run `check-query` again for current source.

### Create a persistent local target

To use the interactive proof tools or keep working on the local
implementation, preview the target and then generate it.

```sh
theseus start --target fresh --function hits --tu search.cpp \
  --from-query "$QUERY" --expect-lock "$DIGEST" --preview --json
theseus start --target fresh --function hits --tu search.cpp \
  --from-query "$QUERY" --expect-lock "$DIGEST" --json
```

Theseus rechecks the original statement in a temporary directory. It
ignores the old proof, translates the local definition and reconstructs
the query, including its examples. The generated `Spec.lean` must be
byte-identical to the original. A different argument order or private
slot budget can change the theorem. Theseus reports `unsupported` before
creating the target in that case. Omit `--contract`, all explicit predicate flags and
`--examples` when reusing a query.

Compare `originalSelection` and `originalTranslation` with the local
signature, parameters, build entry and `translation`. The response says
`review: "statement-only"`. A generated target still needs its own
review, lock and proof. After reviewing the local files, run

```sh
theseus lock --target fresh --json
# Set LOCAL_DIGEST to the reviewed lock for the new implementation.
theseus trust --target fresh --expect-lock "$LOCAL_DIGEST" --json
```

The new theorem concerns the local translation. It establishes no
equivalence between builds. For a source edit in the same pinned build,
use [check-change](#check-a-change-in-ci).

## Pick the intended result

| Contract | Return value | Input order |
| --- | --- | --- |
| `count-equal` | Number of elements equal to the key | Any |
| `count-ne` | Number different from the key | Any |
| `count-lt`, `count-le` | Number below or at most the key, respectively | Any |
| `count-gt`, `count-ge` | Number above or at least the key, respectively | Any |
| `lower-bound` | First index with value ≥ key, or length | Nondecreasing |
| `upper-bound` | First index with value > key, or length | Nondecreasing |

On `[2, 4, 4, 8]` with key 4, the two searches return 1 and 3.
On sorted inputs, `count-lt` and `lower-bound` always return the same
number. Choosing `lower-bound` restricts the guarantee to sorted inputs.

## Infer a query about neighbors

When the requirement involves adjacent readings, start with

```sh
theseus spec --infer-neighbors --json
```

This combines 12 [endpoint searches](#find-the-first-matching-pair)
with 12 [integer flags](#check-ordering-across-the-whole-slice),
six [counts](#count-pairs-within-a-slice) and six
[longest runs](#find-the-longest-ordered-interval). No implementation, key
or prior choice of return convention is needed. The first question
uses `[0,0,0]`. An answer of 2 identifies a count of matching pairs.
An answer of 3 could mean a search that missed or a run spanning the
entire slice. Answers 0 and 1 can also have several meanings.
Answer the next `question.xs` from the requirement.

Here are six possible requirements for a timestamp reader.

| Input | First drop starts | Sorted prefix ends | Is sorted | Has repeat | Repeat count | Longest sorted run |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `[0,0,0]` | 3 | 3 | 1 | 1 | 2 | 3 |
| `[0,1,2]` | 3 | 3 | 1 | 0 | 0 | 3 |
| `[2,1,0]` | 0 | 1 | 0 | 0 | 0 | 1 |
| `[]` | 0 | 0 | 1 | 0 | 0 | 0 |
| `[1,0,0]` | 0 | 1 | 0 | 1 | 1 | 2 |

The first three rows leave at most two contracts. If needed, a fourth
question uses an empty input to distinguish flags or a mixed triple
to tell a prefix from a run starting later. For the repeat count,
the first three rows suffice.

```sh
printf '%s\n' '[{"xs":[0,0,0],"expected":2},{"xs":[0,1,2],"expected":0},{"xs":[2,1,0],"expected":0}]' > repeats.json
theseus spec --infer-neighbors --examples repeats.json --json
```

The returned `arguments` select `--contract pair-repeats`. The adaptive
interview stops as soon as only one of the 36 contracts remains.
Review the domain and predicate before using `start`. Uniqueness is
relative to this set of contracts.

## Find the first matching pair

A log reader wants to know how many timestamps can be processed in order.
The first decrease ends the usable prefix. For `[2,2,1]`, the pair
`(2,1)` begins at index 1 and the first out-of-order timestamp is at
index 2. Use `adjacent-fall` for the former and `sorted-until` for the
latter. The input itself need not be sorted.

```sh
theseus spec --infer-adjacent --json
```

The first question uses `[0,0,0,1,2,1]`. Its first tie, rise and fall
start at indices 0, 2 and 4. Answer 5 selects `sorted-until` immediately.
Answer 0 leaves three possibilities. On the next input `[0,1,0]`, answer
3 selects `adjacent-equal`, 0 selects `adjacent-nondecrease` and 1 selects
`adjacent-nonincrease`. Record the intended answers as
`[{"xs":[0,0,0,1,2,1],"expected":0},{"xs":[0,1,0],"expected":3}]` and
pass the file to `spec --infer-adjacent --examples FILE`.

| First matching pair `(a,b)` | Index of `a` | Index of `b` |
| --- | --- | --- |
| `a == b` | `adjacent-equal` | `first-repeat` |
| `a != b` | `adjacent-different` | `first-change` |
| `a < b` | `adjacent-rise` | `descending-until` |
| `a > b` | `adjacent-fall` | `sorted-until` |
| `a <= b` | `adjacent-nondecrease` | `strictly-descending-until` |
| `a >= b` | `adjacent-nonincrease` | `strictly-sorted-until` |

All twelve contracts return the original length on a miss. Empty input
returns 0 and a singleton returns 1. Every comparison is between actual
neighbors. Use [transition counts](#count-transitions-between-readings)
when the first reading has a predecessor outside the batch.

The [SDK example](../examples/terminal/adjacent) contains a `for` loop
returning `i` and a `while` loop returning `i - 1`. Both start at 1, test
`i < n` before reading and return `n` on exhaustion.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/adjacent" ./adjacent
cd adjacent
theseus spec --infer-adjacent --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus start --target sorted --function sorted_until --contract sorted-until --examples cases.json
theseus check --target sorted
theseus start --target repeated --function adjacent_equal --contract adjacent-equal
theseus check --target repeated
```

Review which endpoint is returned and whether ties break the ordering.
Changing `>` to `>=` shortens the accepted prefix on `[0,0]` from 2 to 1.
After reviewing and locking the original spec, try that edit and run
`check-change --target sorted --expect-lock DIGEST --from-boundaries`.
The regression predicate takes a two-argument function pointer.

## Check ordering across the whole slice

A binary search needs a sorted input. Before using a new data source,
you can check that the sequence is nondecreasing with an integer flag.
For the [adjacent example](../examples/terminal/adjacent) above, save
the following as `order.json`.

```json
[
  {"xs": [], "expected": 1},
  {"xs": [0,0], "expected": 1},
  {"xs": [0,1], "expected": 1},
  {"xs": [1,0], "expected": 0}
]
```

```sh
theseus spec --infer-order --examples order.json --json
theseus start --target ordered --function is_sorted --contract is-sorted --examples order.json
theseus check --target ordered
theseus start --target repeat --function has_repeat --contract has-repeat
theseus check --target repeat
```

`spec --infer-order` also works without examples. It first asks about
the empty input. Answer 1 for a property of every pair, 0 for a property
that needs a witness. A singleton has the same answer. The next questions
use a tie, a rise or a fall. Follow `question.xs` until the response
contains `arguments`. Four answers suffice in the worst case. Three
binary answers could select at most eight contracts.

| Relation on neighbors `a,b` | True on every pair | True on some pair |
| --- | --- | --- |
| `a <= b` | `is-sorted` | `has-nondecrease` |
| `a < b` | `is-strictly-sorted` | `has-rise` |
| `a >= b` | `is-descending` | `has-nonincrease` |
| `a > b` | `is-strictly-descending` | `has-fall` |
| `a == b` | `is-constant` | `has-repeat` |
| `a != b` | `no-adjacent-equal` | `has-change` |

For a universal check, return 0 on the first violation and 1 after
the loop. For an existential check, return 1 on the first witness and
0 after the loop. Both forms use a cursor starting at 1.

For transitive universal comparisons the generated `Proof.lean` includes
`Audit.pairwise` and `Audit.checkOrder`. For `is-sorted` the latter proves
a modeled call returning `(decide (xs.Pairwise (· ≤ ·))).toNat`.
This is the order condition used in the lower and upper bound contracts.
Verifying a caller that chains both functions requires a separate proof.
The distinction matters for inequality. On `[1,2,1]`, the result of
`no-adjacent-equal` is 1 even though the first and last values agree.

### Explain the first violation

Try two drops in the same input. Both `is-sorted` and `sorted-until`
explain the first one. Their expected results differ.

```sh
printf '%s\n' '[{"xs":[2,2,1,-1],"expected":0}]' > check.json
printf '%s\n' '[{"xs":[2,2,1,-1],"expected":2}]' > prefix.json
theseus spec --contract is-sorted --examples check.json --json
theseus spec --contract sorted-until --examples prefix.json --json
```

Both responses include

```json
{"firstViolations":[{"sample":0,"index":2,"previous":2,"current":1,"lemma":"Audit.violation0"}]}
```

The index is zero-based and points to the second element of the
offending pair. Here `[2,2]` is still sorted. Adding 1 breaks the order.
After `start` and a successful `check`, inspect these facts in `Proof.lean`.

- `Audit.violation0` checks the reported prefix length and both input values.
- `Audit.sortedPrefix` proves that for every valid length `k`, the first
  `k` elements are ordered exactly when `k` is at most the reported length.
  It also proves that the next pair violates the relation when there is one.
- `Audit.whole` relates an entirely ordered list to a full-length prefix.
  For a flag, `Audit.accepted` proves that this is precisely when it returns 1.

If the examples conflict with the chosen contract, inspect the
`firstViolation` inside each prediction. For example, claiming that
`[2,2,1,-1]` is sorted produces a predicted result of 0 and the same
pair at index 2 before any files are generated. A refutation also
reports the pair if its input violates the reviewed relation.
Replaying the archive reconstructs the explanation from that input.
An edited implementation can reject a valid input. In that case
there is no violating pair to report.

This works for nondecreasing and nonincreasing order, both strict variants
and equality. The latter compares `is-constant` with `first-change`.
For example, the SDK function `first_change` returns 2 on `[7,7,-1]`.

## Count pairs within a slice

To count changes within a batch, compare each reading from index 1
with the reading just before it. There are no pairs in an empty slice
or a singleton. A run of three equal readings contains two equal pairs.

```sh
theseus spec --infer-pair-count --json
```

The question `[1,1,1,1,1,0,-1,0]` contains one rise, two falls and
four ties. Each possible count selects a different contract.

| Answer | Contract | Current compared with previous |
| ---: | --- | --- |
| 1 | `pair-rises` | `>` |
| 2 | `pair-falls` | `<` |
| 3 | `pair-changes` | `!=` |
| 4 | `pair-repeats` | `==` |
| 5 | `pair-nondecreasing` | `>=` |
| 6 | `pair-nonincreasing` | `<=` |

Use the [adjacent project](#find-the-first-matching-pair) configured above.

```sh
theseus start --target rises --function pair_rises --contract pair-rises
theseus check --target rises
theseus start --target ties --function pair_repeats --contract pair-repeats
theseus check --target ties
```

The proof tracks the count on the consumed prefix. The cursor starts
at 1 even for an empty input. The loop must check its bound before
either read. For a nonempty batch, taking the first element as the
previous reading and counting transitions on the tail gives exactly
the same count. The Lean theorem `pair_question_minimal` uses this
identity to show that a single separating example needs at least
eight readings.

## Find the longest ordered interval

A sensor buffer can start with an outlier. On `[3,1,2,2]` the sorted
prefix has length 1. There are two nondecreasing pairs. The longest
nondecreasing interval is `[1,2,2]`, with length 3. The interval can
start or end anywhere, but skipping a reading is forbidden.

```sh
theseus spec --infer-pair-run --json
```

One answer on `[1,0,1,2,2,2,2,2,1]` identifies a contract. The length is
in elements. Empty input returns 0, a singleton returns 1.

| Answer | Contract | Current compared with previous |
| ---: | --- | --- |
| 2 | `longest-decreasing` | `<` |
| 3 | `longest-increasing` | `>` |
| 4 | `longest-changing` | `!=` |
| 5 | `longest-constant` | `==` |
| 6 | `longest-nonincreasing` | `<=` |
| 7 | `longest-nondecreasing` | `>=` |

In the [adjacent project](#find-the-first-matching-pair), try

```sh
printf '%s\n' '[{"xs":[1,0,1,2,2,2,2,2,1],"expected":7},{"xs":[3,1,2,2],"expected":3}]' > runs.json
theseus spec --infer-pair-run --examples runs.json --json
theseus start --target run --function longest_nondecreasing --contract longest-nondecreasing --examples runs.json
theseus check --target run
```

Open `verification/run/Proof.lean`. For each length `n`,
`Audit.contiguous` proves that the result is at least `n` exactly when
a contiguous slice of that length satisfies every adjacent comparison.
For `longest-changing` the values can repeat after an intervening element.

For each example, `longestIntervals` reports the leftmost maximum.
Here is the second row for the command above.

```json
{"sample":1,"start":1,"endExclusive":4,"values":[1,2,2],"lemma":"Audit.interval1"}
```

`Audit.interval1` checks the result length, the slice at that offset,
every comparison in it and the absence of an earlier match of that length.
The C++ function returns only the length. The interval explains that result.
If the expected answer is inconsistent, inspect `predictions[].longestInterval`
for a concrete interval under each remaining candidate.

The planner handles the loop shape in `longest_nondecreasing` and
`longest_constant`. Start both lengths and the cursor at zero. Initialize
both lengths to one on the first iteration, then extend and update the
maximum on a match or reset the current length to one on a mismatch.
The comparison comes from the objective on two elements. The proof
checks both locals on every path, including the first iteration with
no predecessor.

## Count new records

A caller can split measurements into batches and carry the best reading
so far as `key`. To count new highs, compare each reading with the maximum
of the key and **all** earlier readings. Use the minimum for new lows.
The initial record contributes no count. All variants return 0 on empty input.

On `[4,1,2,4]` with key 0, four plausible requirements give four answers.

| Result | Meaning | Contract |
| ---: | --- | --- |
| 1 | Only the first 4 sets a new high | `record-high` |
| 2 | The last 4 also ties the record | `record-high-or-tie` |
| 3 | The first 4, the 2 and the last 4 exceed their immediate predecessor | `count-rises` |
| 4 | Every value exceeds the fixed threshold | `count-gt` |

When you know the requirement concerns records, `theseus spec --infer-records --json`
uses the shortest separating input, `[0,0,1]` with initial record 0.
The answers for `record-low`, `record-high`, `record-low-or-tie` and
`record-high-or-tie` are respectively 0, 1, 2 and 3. Use the SDK example
to try the strict high policy.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/records" my-records
cd my-records
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus spec --infer-records --examples cases.json --json
theseus start --target highs --function record_high --contract record-high --examples cases.json --preview
# Review the strict comparison, initial record and argument order.
theseus start --target highs --function record_high --contract record-high --examples cases.json
theseus check --target highs
```

`Audit.recordAt` proves exactly when the count increases by one, using
every earlier input and the key. `Audit.recordBatches` proves that the
count on a concatenated list equals the sum of the counts on its parts
when the second part receives the correct final record from the first.
The contract returns the count alone. The caller must retain or recompute
the extremum to continue a stream.

A common error is to assign `best = p[i];` after the conditional. That
counts rises. With initial record 0 the last 1 in `[1,0,1]` is a rise
and a tie. A strict record counter must still return 1.

## Count transitions between readings

A stream arrives in batches. Count each rise relative to the preceding
reading, including the transition into the batch. In the examples
`key` supplies the last reading from the preceding batch. The counter
starts at zero. For `[1,1]` with key 0 there is one rise, even though
both readings exceed zero.

Run `theseus spec --infer-transition --json` without any source files.
It asks about `[1,1,1,1,1,0,-1]` after a previous reading of 0. There
is one rise, four equal steps and two falls. The intended count picks
one contract.

| Answer | Comparison of current to previous | Contract |
| ---: | --- | --- |
| 1 | `>` | `count-rises` |
| 2 | `<` | `count-falls` |
| 3 | `!=` | `count-changes` |
| 4 | `==` | `count-repeats` |
| 5 | `>=` | `count-nondecreasing` |
| 6 | `<=` | `count-nonincreasing` |

These are counts of individual steps. A repeated reading contributes
to the two non-strict comparisons. The repository theorem
`transition_question_minimal` in `tests/terminal/Transitions.lean`
shows that no shorter single input can distinguish all six contracts,
regardless of seed.

The [transitions example](../examples/terminal/transitions) contains
a `for` loop for rises and a `while` loop for repeats. The supplied
answer of 1 selects the first function's contract.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/transitions" ./transitions
cd transitions
theseus spec --infer-transition --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus start --target rises --function rises --contract count-rises --examples cases.json
theseus check --target rises
theseus start --target repeats --function repeats --contract count-repeats
theseus check --target repeats
```

The generated objective pairs `key :: xs` with `xs` and counts pairs
matching the comparison. The first component is the predecessor, the
second is the current reading. For an empty input the count is zero.
The proof tracks the most recent consumed value, or the seed when
the prefix is empty. It checks that the saved value advances on hits
and misses and that the count never exceeds the number of consumed
elements. Each example uses six private slots.

The repository theorem `transitions_append` proves that the counts of
two batches add up to the count of their concatenation when the second
batch starts with the last reading of the first. An empty batch leaves
the predecessor unchanged. For `[4,7]` followed by `[7,2]` with seed 0,
the rise counts are 2 and 0. Restarting the second batch with seed 0
would introduce a spurious rise. This law concerns the mathematical
counts. A C++ caller accumulating batch totals must also ensure its
own addition fits.

After [review and locking](#start-with-an-existing-project), delete
`prev = p[i];` from `rises` and run `theseus check-change --target rises
--expect-lock DIGEST --from-boundaries --json`. Every singleton still
works. The pair `[1,1]` with key 0 reveals the stale predecessor. The
edited function returns 2 instead of 1.

## Choose a value or a position

Does a peak query return the highest reading or the time it occurred?
For an integer slice, try

```sh
theseus spec --infer-extremum --json
```

The example `[-2,4,-2,4]` gives six distinct results. Both values lie
outside the set of possible indices. Each occurs twice.

| Answer | Contract | Meaning |
| ---: | --- | --- |
| −2 | `min-value` | Smallest value |
| 4 | `max-value` | Largest value |
| 0 | `argmin-first` | First minimum |
| 2 | `argmin-last` | Last minimum |
| 1 | `argmax-first` | First maximum |
| 3 | `argmax-last` | Last maximum |

The two value functions initialize their accumulator from `p[0]`.
They require a nonempty slice of signed 32-bit values. Use
`{"xs":[],"expected":null}` for this exclusion. Empty input with
an expected result of 0 keeps the four position contracts instead.
If the caller supplies an initial value, see [seeded extrema](#reduce-signed-values-with-a-seed).

In the [extrema project](#locate-a-minimum-or-maximum), try

```sh
printf '%s\n' '[{"xs":[-2,4,-2,4],"expected":-2},{"xs":[],"expected":null}]' > minimum.json
theseus spec --infer-extremum --examples minimum.json --json
theseus start --target minimum --function min_value --contract min-value --examples minimum.json
theseus check --target minimum
```

`Audit.emptyExcluded` records the excluded input. For every nonempty list,
`Audit.extremal` proves that the selected **value** belongs to the input
and is at most every element. `Audit.atIndex` relates the same value to
the [first and last minimum positions](#locate-a-minimum-or-maximum).
For `max-value` the order reverses. The execution guarantee still needs
the declared length, element range and caller memory premises.

## Locate a minimum or maximum

An event log can reach its peak more than once. Ask which position to
return before choosing the comparison. All four contracts return zero
on an empty slice, where zero denotes the end and no read is valid.

```sh
theseus spec --infer-arg-extremum --json
```

One input, `[0,1,0,1]`, separates all four contracts. No shorter
input provides four distinct valid positions.

| Answer | Contract | Update the best index when |
| ---: | --- | --- |
| 0 | `argmin-first` | `p[i] < p[best]` |
| 1 | `argmax-first` | `p[i] > p[best]` |
| 2 | `argmin-last` | `p[i] <= p[best]` |
| 3 | `argmax-last` | `p[i] >= p[best]` |

If a previous example already identifies the minimum, the next question
can be just `[0,0]`. A result of 0 selects the first occurrence, 1 the last.

Try the [extrema project](../examples/terminal/extrema) in a fresh directory.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/extrema" ./extrema
cd extrema
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus spec --infer-arg-extremum --examples cases.json --json
theseus start --target low --function argmin_first --contract argmin-first --examples cases.json
theseus check --target low
```

The loop starts with index zero and considers each remaining element
from index one. At each comparison the proof shows that the incumbent
is inside the consumed prefix, so both array reads are valid.
In `verification/low/Proof.lean`, `Audit.extremal` states that on a nonempty
input the returned position is in range, its value is at most every
input value and its index is at most every other index with that value.
`Audit.allCalls` connects that result to execution of the selected function.

## Reduce signed values with a seed

Use `--contract seeded-max` for the largest of the seed and all
elements, or `--contract seeded-min` for the smallest. The seed
participates even for a nonempty list. For example, on `[-8,-3,-6]`
a maximum seeded with −4 gives −3. Seeding with zero gives zero.
An empty slice always returns the seed.

```cpp
int peak(int seed, const int *p, int n) {
    int i = 0;
    int best = seed;
    while (i < n) {
        if (p[i] > best) best = p[i];
        ++i;
    }
    return best;
}
```

Save these examples as `peak.json`. The field `key` supplies the seed.

```json
[
  {"xs":[], "key":-7, "expected":-7},
  {"xs":[-8,-3,-6], "key":-4, "expected":-3},
  {"xs":[43,42], "key":0, "expected":43}
]
```

```sh
theseus spec --contract seeded-max --examples peak.json --json
theseus start --target peak --function peak --contract seeded-max --examples peak.json
theseus check --target peak --json
```

Check the reported roles `["key","data","length"]` for this signature.
The objective is `xs.foldl max key`. The loop invariant records the
maximum on the processed prefix. The spec bounds the seed and every
element to the signed 32-bit range, along with the existing length
bound. Lean proves the result fits because each step selects one of
its operands. Negative expected results remain signed in a refutation,
a replayed archive and the emitted native regression.

Compare `p[i]` with `best` on every iteration. Changing it to compare
with `seed` instead can return 42 on the last example. After
[review and locking](#start-with-an-existing-project), use
`check-change --target peak --expect-lock DIGEST --json` to test an edit.

## Choose a signed fold with one question

Run `theseus spec --infer-fold --json` without a project, or pass
`--examples FILE` to narrow the list first. All four candidates return
the seed on an empty slice. One element is enough to separate them.

| Input | Seed | Expected | Contract |
| --- | ---: | ---: | --- |
| `[-2]` | 3 | −2 | `seeded-min` |
| `[-2]` | 3 | 3 | `seeded-max` |
| `[-2]` | 3 | 1 | `seeded-sum` |
| `[-2]` | 3 | −6 | `seeded-product` |

Take the answer from the caller's requirement. A unique result includes
`arguments` ready for `start --preview` with the original examples file.
The conclusion is relative to these four contracts. The interview
does not inspect source code. See the Lean check
`fold_question_separates` in `tests/terminal/Interview.lean`.

## Stop at the first threshold crossing

An upload monitor must report the first entry that takes a running
balance to 7 or higher. On `[4,-3,6,-4,5]` the first three totals are
4, 1 and 7. Return index **2**. Requiring the total to exceed 7 would
instead return index 4. Both contracts return −1 if the scan ends
without a hit. The initial zero is never tested.

For an exact balance, overshooting the target can change the answer.
With a target of 7 and entries `[9,-2]`, `prefix-ge` returns 0 and
`prefix-eq` returns 1. To detect the first departure from a target, use
`prefix-ne`. On `[7,0,-2,2]` it returns 2 even though the final total is 7.

Ask `theseus spec --infer-crossing --json`. The two inputs approach
zero from opposite sides. With a key of zero, the pair of answers
identifies one of six stopping rules. Both two-element inputs are
as short as possible for a fixed pair (`tests/terminal/Interview.lean`).
On any first element, three comparisons stop together. A second input
with one element can separate at most two of those answers. This applies
in either order, even when the two examples use different keys.

| Test after each addition | Answer on `[-1,1]` | Answer on `[1,-1]` | Contract |
| --- | ---: | ---: | --- |
| Total ≥ key | 1 | 0 | `prefix-ge` |
| Total > key | −1 | 0 | `prefix-gt` |
| Total ≤ key | 0 | 1 | `prefix-le` |
| Total < key | 0 | −1 | `prefix-lt` |
| Total = key | 1 | 1 | `prefix-eq` |
| Total ≠ key | 0 | 0 | `prefix-ne` |

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/crossing" my-threshold
cd my-threshold
theseus spec --infer-crossing --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus start --target reached --function prefix_ge --infer-keyed --examples cases.json
theseus check --target reached
```

In the same project, prove that a later entry can bring the balance
back to the exact target. The first two rows select `prefix-eq` within
`--infer-crossing`. The last row tests the overshoot.

```sh
cat > exact.json <<'JSON'
[{"xs":[-1,1],"key":0,"expected":1},
 {"xs":[1,-1],"key":0,"expected":1},
 {"xs":[9,-2],"key":7,"expected":1}]
JSON
theseus spec --infer-crossing --examples exact.json --json
theseus start --target exact --function prefix_eq --infer-crossing --examples exact.json
theseus check --target exact
```

Each [C++ function](../examples/terminal/crossing/crossing.cpp) adds the
current element to a signed total, then returns the current index on
a hit. The generated `Audit.first` covers the hit, every earlier
comparison and the case where no total matches. Here is the loop
from `prefix_ge`.

```cpp
int sum = 0;
for (int i = 0; i < n; ++i) {
    sum += p[i];
    if (sum >= key) return i;
}
return -1;
```

### Verify the effect of an unread suffix

An addition must fit even if its result would trigger the return.
Only the values up to and including the hit are added. At threshold
2147483647, compare these rows from [the examples](../examples/terminal/crossing/cases.json).

| Input | `prefix-ge` | `prefix-gt` | `prefix-eq` | `prefix-ne` |
| --- | --- | --- | --- | --- |
| `[2147483647,1]` | 0 | `null` | 0 | `null` |
| `[2147483646,2]` | `null` | `null` | `null` | 0 |

The two rows show why `diff-query` reports `incomparable` when
switching between `prefix-eq` and `prefix-ne`. On each row only one
comparison stops before the overflowing addition.

Changing `>=` to `>` loses an admitted call. `diff-query` reports
`narrower` and shows a domain witness as well as a changed return
on a shared input. The regression test in `tests/terminal/crossing.py`
isolates the return change on `[0]` at threshold 0.

After a hit, append any valid array elements without proving bounds
on later sums. The entire slice still needs to satisfy the length,
element and caller-memory conditions. Append this example to
`verification/reached/Proof.lean` and run `theseus check --target reached`.

```lean
example (ys : List Int) (length : ys.length ≤ 2147483646)
    (items : ∀ y ∈ ys, -2147483648 ≤ y ∧ y ≤ 2147483647) :
    App.ReturnsOn ([2147483647] ++ ys) 2147483647 0 := by
  exact App.Audit.appendCall [2147483647] ys 2147483647
    (by unfold App.allowed; decide) (by decide)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) items
```

## Measure motion or deviation from a target

A motor controller logs position readings in batches. From position 1,
the readings `[-2,0]` describe a move of 3 followed by a move of 2.
The total travel is **5**. If 1 is the target position, the same
readings have errors of 3 and 1. The total absolute deviation is **4**.

The question from `theseus spec --infer-distance --json` uses exactly
this input. Even in `--infer-keyed`, answering 5 selects
`total-variation` and 4 selects `sum-abs-deviation`. One reading
always gives the same answer under both policies.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/distance" my-motion
cd my-motion
theseus spec --infer-distance --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus start --target motion --function total_variation --infer-keyed --examples cases.json
theseus check --target motion
```

The [C++ loop](../examples/terminal/distance/distance.cpp) compares
before subtracting. Its total starts at zero. Each term is nonnegative,
so a bound on the final mathematical total also bounds every earlier
total and every individual difference. The signed domain checks the
length, readings, initial reference and final total. An empty input
returns 0. A difference or sum above 2147483647 excludes the call.

Inspect `exclusions` to locate the first unsafe operation. Starting at
−1, the first reading −2147483648 contributes 2147483647. When the
next reading is 0, travel fails on subtraction, 0 − (−2147483648).
Deviation fails on addition, 2147483647 + 1. The mathematical totals
can be computed even though the modeled calls are excluded.

The generated proof includes reusable statements about the objective.

* `Audit.batches` splits a sequence at any boundary. For motion,
  carry the last position across batches. For deviation, keep the target.
* `Audit.steady` characterizes a zero result. `Audit.shift` proves that
  changing the coordinate origin for all values leaves the total unchanged.
* `Audit.span` bounds the absolute gap between any two readings, including
  the initial reference. `Audit.safe` characterizes the prefix sum bounds.

### Prove a call for any batch of signed 16-bit readings

With at most 32768 readings, every difference is at most 65535.
Append this to `verification/motion/Proof.lean` and run
`theseus check --target motion`.

```lean
example (xs : List Int) (key : Int) (length : xs.length ≤ 32768)
    (readings : ∀ x ∈ key :: xs, -32768 ≤ x ∧ x ≤ 32767) :
    App.ReturnsOn xs key (App.objective xs key) :=
  App.Audit.boundedCall xs key (-32768) 32767 (by omega) (by decide)
    readings (by omega)
```

The bound is sufficient. For a longer batch with little movement,
`Audit.allCalls` still accepts a proof of the exact domain.
The regression test in `tests/terminal/distance.py` removes the
assignment to `previous`. It checks and replays a return of 4 on
the original two-reading example where 5 was required.

## Find the first matching window

A service tracks how many requests it finishes each minute minus how
many arrive. Find the first two-minute interval in which it keeps up.
On `[-4,1,-1,3]` the full sums are −3, 0 and 2. The first nonnegative
interval is `[1,-1]`, so return its **zero-based start 1**. Requiring
a strictly positive total moves the answer to 2.

Here `key` is the **window width**. Each full sum is compared with
zero. Return −1 if no complete window matches, including on a short
input whose partial sums fit. A width of zero or less excludes the
call. For a running sum from the beginning of the array with `key` as
the threshold, use [prefix search](#stop-at-the-first-threshold-crossing).

`theseus spec --infer-window-first --json` asks about two inputs at
width 1. The answers distinguish all six tests.

| Full window sum | Answer on `[-1,0]` | Answer on `[1,0]` | Contract |
| --- | ---: | ---: | --- |
| ≥ 0 | 1 | 0 | `window-first-ge` |
| > 0 | −1 | 0 | `window-first-gt` |
| ≤ 0 | 0 | 1 | `window-first-le` |
| < 0 | 0 | −1 | `window-first-lt` |
| = 0 | 1 | 1 | `window-first-eq` |
| ≠ 0 | 0 | 0 | `window-first-ne` |

Try the [C++ search loops](../examples/terminal/windows/first.cpp)
with the two answers for `window-first-ge` and the service example.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/windows" my-queue
cd my-queue
cat > queue.json <<'JSON'
[{"xs":[-1,0],"key":1,"expected":1},
 {"xs":[1,0],"key":1,"expected":0},
 {"xs":[-4,1,-1,3],"key":2,"expected":1}]
JSON
theseus spec --infer-window-first --examples queue.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus start --target catchup --tu first.cpp --function window_first_ge --infer-window-first --examples queue.json
theseus check --target catchup
```

For sample 2, the `windows` entry has role `hit`, start 1 and
exclusive end 3. In `verification/catchup/Proof.lean`, `Audit.first`
rules out every earlier start. `Audit.missing` characterizes a return
of −1. `Audit.appendCall` preserves a successful result when appending
readings that satisfy the element and length bounds.

Only arithmetic through the first match must fit a signed 32-bit
integer. At width 2, `[-1,1,2147483647]` starts with a zero sum.
`window-first-ge` returns 0. With `window-first-gt`, removing −1
leaves 1, then adding 2147483647 overflows. The required answer is
`null`. The regression test in `tests/terminal/window_first.py` also
covers overflow during removal, before the next addition.

## Find the best fixed-width sum

A monitor reports the largest total over exactly three consecutive
readings. The previous sample leaves the window before the new one
enters. On `[-8,4,5,-9]`, width 3 gives 1 from `[-8,4,5]`. Changing
the width to 2 gives 9 from `[4,5]`. The same proof covers both calls.

Ask `theseus spec --infer-window --json`. For `[0,-1,0,4,0]` with
width 2 the full sums are −1, −1, 4 and 4. One answer selects a
contract, including the tie rule for a returned zero-based position.

| Return value | Minimum | Maximum |
| --- | --- | --- |
| Sum | −1 → `window-min` | 4 → `window-max` |
| First start | 0 → `window-argmin-first` | 2 → `window-argmax-first` |
| Last start | 1 → `window-argmin-last` | 3 → `window-argmax-last` |

The first full sum must compete even when negative. A shorter input
returns 0 for sums and −1 for positions if its partial sums fit.
Give `null` for a nonpositive width or an unsafe arithmetic step.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/windows" my-monitor
cd my-monitor
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus spec --infer-window --examples cases.json --json
theseus start --target peak --tu windows.cpp --function window_max --infer-window --examples cases.json --preview
# Confirm the order of subtraction and addition in the implementation.
theseus start --target peak --tu windows.cpp --function window_max --infer-window --examples cases.json
theseus check --target peak
```

The [example loops](../examples/terminal/windows/windows.cpp) first
build the initial window. The maximum loop uses
`total = total - p[i - width] + p[i]`. The minimum loop performs the
same operations with `-=` and `+=`. A shared addition after an
optional removal works too.

```cpp
if (i >= width) total -= p[i - width];
total += p[i];
if (i + 1 == width || (i + 1 > width && total > best)) best = total;
```

At width 1 on `[2147483647,1]`, moving the addition before the removal
would evaluate 2147483647 + 1. The planner diagnoses that order.
The signed 32-bit domain covers all input values, the length, the
width, each partial and full sum, and the value between those two
operations. Reordering the arithmetic can change the safe domain.

For example, at width 3 the two full sums in
`[-1,2147483647,1,-1]` both equal 2147483647. Removing −1 leaves
2147483648. Read `exclusions` to see the subtraction at index 3.
The `windows` entry for [sample 7](../examples/terminal/windows/cases.json)
locates the overflowing pair `[2147483647,1]` at indices 1 and 2.
Even when no full window exists, `[2147483647,1]` at width 3 fails
during the second addition.

In the checked proof, `Audit.window7` certifies the slice and its
out-of-range sum. `Audit.short` covers the fallback, `Audit.attained`
locates a full window reaching the answer, and `Audit.optimal` compares
it with every other full window. Each admitted example also has an
`Audit.callN` theorem about the translated function.

### Return the start of the busiest interval

A monitoring system needs to open a trace at the beginning of the
busiest interval. If multiple intervals tie, open the earliest one.
In [the C++ example](../examples/terminal/windows/indices.cpp) the
first full sum initializes the best score. Later sums must beat it.

```cpp
if (i + 1 == width || (i + 1 > width && total > best)) {
    best = total;
    start = i + 1 - width;
}
```

From the `my-monitor` directory above, use the
[index examples](../examples/terminal/windows/indices.json).

```sh
theseus spec --infer-window --examples indices.json --json
theseus start --target first --tu indices.cpp --function window_argmax_first --infer-window --examples indices.json
theseus check --target first
```

Read `verification/first/Proof.lean`. The theorem `Audit.missing` proves
that −1 occurs exactly when there is no full window. `Audit.attained`
proves the returned index is in range and the window reaches the best
sum. `Audit.optimal` compares the sum and start with every full window.
For the first example, `Audit.window0` links the result 2 to the slice
`[0,4]` with sum 4. The interval is half-open, from 2 to 4.

Changing `>` to `>=` changes the result even though every sum stays the
same. The regression test in `tests/terminal/window_indices.py` locks
the first-start contract, makes this edit and runs `check-change
--from-examples`. At width 2 on `[0,4,0]`, it expects 0 and observes 1.
The test replays the refutation without the source file and runs the
generated C++ regression against both versions.

### Recover the first or last optimal window

On `[1,2,1]` with width 2, windows at starts 0 and 1 both sum to 3.
An agent can use either position to describe a returned sum.
Append this to the generated `verification/peak/Proof.lean` above and
run `theseus check --target peak`.

```lean
open Theseus.Framework.Buffer.Scalar

example (xs : List Int) (key : Int) (full : key.toNat ≤ xs.length)
    (last : Bool) (valid : App.allowed xs key) :
    App.ReturnsOn xs key (windowSum xs key.toNat
      (windowStart xs key.toNat (windowBetter true last))) := by
  rw [← windowStartBest xs key.toNat true last full]
  exact App.Audit.allCalls xs key valid
```

The first argument of `windowBetter` selects a maximum (`true`) or
minimum (`false`). The second selects the earliest (`false`) or latest
(`true`) start on ties. `windowRank` proves the index is in range and
beats every other full window under that ordering. `windowStartBest`
connects it to the sum. This proof still describes a C++ call returning
a sum. The start index is computed in Lean. Both laws require a full
window to exist.

### Discharge the machine bounds from a sensor range

Suppose a sensor produces signed 16-bit values. A window of 600
readings can hold at most 600 × 32767 and at least 600 × (−32768).
These bounds cover the partial sums, the retained values and the
final sum, even when the stream is much longer than 600.

Append the following to `verification/peak/Proof.lean` in the project
above and run `theseus check --target peak`.

```lean
example (xs : List Int) (length : xs.length ≤ 2147483647)
    (sensor : ∀ x ∈ xs, -32768 ≤ x ∧ x ≤ 32767) :
    App.ReturnsOn xs 600 (App.objective xs 600) :=
  App.Audit.boundedCall xs 600 (-32768) 32767 length (by decide)
    sensor (by decide) (by decide)
```

`Audit.bounded` proves the domain alone. `Audit.boundedCall` also
proves the function returns the specified optimum. Supply a positive
width, the bounds on each reading and the two product inequalities
in Lean integers. This test is sufficient. If it fails, individual
calls may still satisfy `allowed` through their actual sums.

## Find the largest rise or drop

A sensor previously read 10, then reported `[8,2,6,11]`. The biggest
rise was 9, from 2 to 11. The biggest drop was 8, from the previous
reading of 10 to 2. Subtracting the minimum from the maximum would
incorrectly give a drop of 9 because the value 11 came later.

Choose `max-rise` for the largest later reading minus an earlier
reading, or `max-drop` for the largest earlier reading minus a later
one. The same position can serve as both endpoints. An empty batch
and a batch with no movement in the requested direction return zero.

Try `theseus spec --infer-excursion --json`. For `key = -1` and `xs = [2]`,
an answer of 3 selects `max-rise` and 0 selects `max-drop`. If each
element describes an adjustment to a running total, −1 selects
`balance-min` and 1 selects `balance-max`. The [SDK example](../examples/terminal/excursions/excursions.cpp)
includes [answers](../examples/terminal/excursions/cases.json) for a rise.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/excursions" my-sensor-log
cd my-sensor-log
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus spec --infer-excursion --examples cases.json --json
theseus start --target climb --function max_rise --infer-excursion --examples cases.json --preview
# Review whether the previous reading should be eligible as an endpoint.
theseus start --target climb --function max_rise --infer-excursion --examples cases.json
theseus check --target climb
```

The opening reading has index 0. Reading 1 is `xs[0]`. The proof
of `Audit.orderedPair1` checks the two endpoint values, their order
and the difference in the sample above. `Audit.attained` and
`Audit.optimal` cover every input, including ties. `Audit.safe` proves
that the differences checked by the scan fit exactly when the optimum
is at most 2147483647. The domain also requires signed 32-bit readings
and a length representable as a signed 32-bit integer.

For example, a change from −2147483648 to 2147483647 excludes
`max-rise` because the difference is 4294967295. A drop of zero is
safe here. The C++ loop updates its running high and skips subtraction.
Check `orderedPairs` for the endpoints and `exclusions` for the arithmetic.

### Prove a requirement stated in changes

Suppose a logger sends changes `[-2,-6,4,5]` relative to 10. The C++
function still receives the reconstructed readings `[8,2,6,11]`. A
rise of 9 is the largest contiguous sum of changes, from `[4,5]`.
A drop of 8 is the negative of the smallest sum, from `[-2,-6]`.
Both allow an empty interval. Append this to the generated
`verification/climb/Proof.lean` and run `theseus check --target climb`.

```lean
open App

example : ReturnsOn [8,2,6,11] 10 9 := by
  have call := Audit.changeCall [-2,-6,4,5] 10 (by decide) (by decide) (by decide)
  rw [show Audit.bestChange [-2,-6,4,5] = 9 by decide] at call
  simpa only [List.scanl_cons, List.scanl_nil, List.tail_cons, Int.reduceAdd] using call
```

For an arbitrary list of changes, `Audit.fromChanges` identifies the
objective on cumulative readings with `Audit.bestChange`. Use
`Audit.toChanges` in the other direction, starting with the readings.
`Audit.shifted` proves that adding the same offset to every reading and
the opening key leaves the mathematical answer unchanged.

`Audit.changeDomain` gives the exact three premises of `Audit.changeCall`.
The length, all cumulative readings including the key, and the optimum
must fit. For instance, adding 1 to an opening reading of 2147483647
puts the next reading out of range. A single change of −2147483648 from
zero keeps the reading in range but the drop of 2147483648 is too large.
Conversion takes place in Lean integers. If the application computes
changes or reconstructs readings in C++, verify that code separately.

## Find the best contiguous sum

A telemetry service records a positive or negative change each minute.
What is the largest gain over any uninterrupted period? On
`[-2,3,4,-8]` the answer is 7 from `[3,4]`. The largest single reading is
4 and the best prefix starting at zero totals 5. On an all-negative day,
can the service skip the period and report zero?

Answer at most two questions with `theseus spec --infer-subarray --json`.
Both minimum and maximum policies are available. Use the last two
columns instead when starting with the broader `--infer-slice` interview.

| Contract | `[-3,-1]` | `[1]` | `[1,2,3]` | `[-1,-2,-3]` |
| --- | ---: | ---: | ---: | ---: |
| `subarray-max` | 0 | 1 | 6 | 0 |
| `subarray-max-nonempty` | −1 | 1 | 6 | −1 |
| `subarray-min` | −4 | 0 | 0 | −6 |
| `subarray-min-nonempty` | −4 | 1 | 1 | −6 |

The `-nonempty` contracts require an interval containing at least one
element. For an empty input give `null` for those contracts and 0 for
the other two. Review the [four C++ loops](../examples/terminal/subarrays/subarrays.cpp)
and the [example answers](../examples/terminal/subarrays/cases.json).

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/subarrays" my-gains
cd my-gains
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus spec --infer-subarray --examples cases.json --json
theseus start --target gain --function subarray_max --infer-subarray --examples cases.json --preview
# Review the empty interval policy and arithmetic domain.
theseus start --target gain --function subarray_max --infer-subarray --examples cases.json
theseus check --target gain
```

Each example with a winning or overflowing interval includes its exact
indices. The end index is exclusive. The CLI shows, for example,

```text
Example 2  optimum  xs[1:3]  [3,4]  sum 7  Audit.sumInterval2
Example 5  overflow  xs[0:2]  [2147483647,1]  sum 2147483648  Audit.sumInterval5
```

After `check`, the named lemmas confirm the bounds, contents and sum
of each interval. The first also checks equality with the objective.
The second proves the sum exceeds the signed upper limit. The report
picks one winner when intervals tie. The C++ contract returns only a sum.

The loop keeps the best sum ending at the previous position. A maximum
discards negative suffixes. A minimum discards positive ones. Both
restart styles below work for
a maximum. The first works with either empty policy. The second uses
zero-initialized sums and permits an empty interval.

```cpp
// Restart directly from the current reading.
if (current < 0) current = p[i];
else current += p[i];
if (current > best) best = current;
```

```cpp
// Remember the result, then prepare for the next iteration.
current += p[i];
if (current > best) best = current;
if (current < 0) current = 0;
```

Every addition must fit in signed 32 bits.
With `[-2147483648,2147483647,1]` every ordinary prefix sum fits.
The maximum scan restarts after the first element, then overflows on the
last one. The minimum scan is safe on this input.

In the generated proof, `Audit.attained` exhibits a decomposition of the
array into a prefix, a winning interval and a suffix. `Audit.optimal`
bounds every eligible interval. For signed inputs `Audit.safe` proves
an equivalent way to check the scan's range. Every interval sum must be
at most 2147483647 for a maximum, or at least −2147483648 for a minimum.

## Track the lowest or highest balance

A warehouse starts with an inventory level and processes a sequence
of signed changes. Its highest level may occur before the last shipment.
Use `balance-max` for this peak or `balance-min` for the lowest level.
Both include the opening level. An empty batch returns that level.

Run `theseus spec --infer-balance --json` to choose among six objectives
with one example. From an opening balance of −2, the changes `[5,-4]`
give the balances `[-2,3,-1]`.

| Answer | Meaning | Contract |
| ---: | --- | --- |
| −2 | Lowest balance | `balance-min` |
| 3 | Highest balance | `balance-max` |
| −1 | Closing balance | `seeded-sum` |
| −4 | Smallest individual change or seed | `seeded-min` |
| 5 | Largest individual change or seed | `seeded-max` |
| 40 | Product including the seed | `seeded-product` |

A single change always ends at the highest or lowest balance. It cannot
distinguish the closing balance from both extrema. The two changes above
suffice. The SDK includes [both loops](../examples/terminal/balances/balances.cpp)
and [reviewable cases](../examples/terminal/balances/cases.json).

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/balances" my-balances
cd my-balances
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus spec --infer-balance --examples cases.json --json
theseus start --target peak --function balance_max --infer-keyed --examples cases.json --preview
# Review the opening balance and the checked domain.
theseus start --target peak --function balance_max --infer-keyed --examples cases.json
theseus check --target peak
```

Every input and every intermediate sum must fit a signed 32-bit integer.
Starting at 2147483647, `[1,-1]` overflows before the cancellation.
Give it `expected: null`. Reversing the adjustments is allowed. Both
operations use the same domain as `seeded-sum`. In the generated proof
`Audit.attained` supplies a prefix that reaches the answer and
`Audit.optimal` bounds the balance of every prefix. The loop proof
tracks the current total separately from the best balance.

## Add signed adjustments to a starting value

Use `--contract seeded-sum` when a batch of adjustments must be applied
in order. For example, this function updates an inventory balance.

```cpp
int balance(const int *changes, int n, int initial) {
    int total = initial;
    for (int i = 0; i < n; i++) total += changes[i];
    return total;
}
```

Save the following rows as `balance.json`. The `key` is the initial
balance. Negative totals are allowed.

```json
[
  {"xs":[],"key":-7,"expected":-7},
  {"xs":[-3],"key":-4,"expected":-7},
  {"xs":[1,-1],"key":2147483647,"expected":null},
  {"xs":[-1,1],"key":2147483647,"expected":2147483647}
]
```

```sh
theseus spec --infer-fold --examples balance.json --json
theseus start --target balance --function balance --contract seeded-sum --examples balance.json
theseus check --target balance --json
```

The objective is `xs.foldl (· + ·) key`. The domain requires the length,
each element and every value in `xs.scanl (· + ·) key` to fit a signed
32-bit integer. This includes the seed and all partial sums. The last
two examples have the same mathematical total. Only the last order is
admitted because adding 1 first would overflow. A null expectation
checks that exclusion. It makes no claim about the C++ result there.

The invariant equates the accumulator with the fold on the consumed
prefix. Each iteration obtains the next range proof from the scan.
The repository test `tests/terminal/sum.py` checks `total += changes[i]`
and `total = total + changes[i]`. Replacing addition with assignment
drops the seed. With initial balance −4 and change −3, the archived
refutation records −3 instead of −7.

## Multiply in order

To check a product such as the number of cells in a grid, use
`--contract seeded-product`. A seed of 1 gives the ordinary product.
Other seeds can represent the number of channels per cell.

```cpp
int cells(const int *sizes, int dimensions, int channels) {
    int total = channels;
    for (int i = 0; i < dimensions; ++i) total *= sizes[i];
    return total;
}
```

```sh
theseus spec --contract seeded-product --json
theseus start --target cells --function cells --contract seeded-product
theseus check --target cells --json
```

The spec permits signed values. It computes `xs.foldl (· * ·) key` and
bounds the inputs and every partial product as for addition. With seed
−2147483648, `[-1,0]` is excluded because the first product is 2147483648.
Reversing the factors gives `[0,-1]`, which is admitted and returns zero.

A sum and a product can each overflow where the other succeeds.
`diff-query` reports both directions. For instance, multiplying
1073741824 by 2 overflows but adding 2 fits. Adding 1 to 2147483647
overflows but multiplying by 1 fits. The repository test
`tests/terminal/product.py` also changes `*=` to `+=` on an admitted
input, where both operations fit but disagree.

### Diagnose the first overflowing operation

When `spec --infer-fold` selects a sum or product, or when you request
one explicitly, each excluded example appears in `exclusions`. If a
numeric expectation conflicts with an overflow, inspect
`predictions[].overflow` in the `inconsistent` response.

For seed −2147483647 and factors `[-1,2147483647,0]` the first step fits.
The second step exceeds the range before the final zero can be used.

```json
{
  "index": 1,
  "accumulator": 2147483647,
  "operator": "*",
  "operand": 2147483647,
  "exactResult": "4611686014132420609",
  "prefix": [-1, 2147483647]
}
```

Both the sample and element indices are zero-based. The exact result
is a decimal string so a JSON reader using floating-point numbers can
preserve every digit. These diagnostics come from the mathematical
contract, without executing the implementation. The repository theorem
`arithmetic_answer_iff` in `tests/terminal/Interview.lean` relates the
predictor to the range conditions and fold result for every input.

## Add matching adjustments

Use `--sum-where` for a signed total starting at zero. Here the key is
a threshold. An empty slice and a slice with no hits both return zero.

```cpp
int total_from(const int *p, int n, int threshold) {
    int total = 0;
    for (int i = 0; i < n; ++i)
        if (p[i] >= threshold) total += p[i];
    return total;
}
```

```sh
theseus spec --sum-where '[[">=","key"]]' --json
theseus start --target total --function total_from --sum-where '[[">=","key"]]'
theseus check --target total --json
```

The same [comparison grammar](#count-elements-matching-a-predicate)
supports one to four clauses. The spec requires a signed 32-bit key,
every input to fit even if skipped, and every intermediate total to
fit. For the threshold −7, the first row below sums −7, −7 and 2.
In the second row, skipping the negative adjustments makes adding
1 overflow. The first bad input is at index 3 in the original array.

```json
[
  {"xs":[-9,-7,0,-7,2],"key":-7,"expected":-12},
  {"xs":[-9,2147483647,-8,1,-1],"key":-7,"expected":null}
]
```

Two filters that differ only on zero give the same sum at every
step. The repository theorem `sum_no_mismatch_iff` in
`tests/terminal/FilterCoverage.lean` proves that comparing singleton
contributions at the clause boundaries suffices for all signed lists.
`diff-query` then reports the same domain as well. When filters make
different contributions, a domain comparison may be `unresolved`.
A witness in only one direction can disprove equality without
establishing inclusion in the other direction.

### Infer the comparison from signed totals

Run `theseus spec --infer-sum '[5]' --json` before choosing any
implementation. This gives 78 filters with one or two comparisons
against 5 or the key. Each question groups candidates by their signed
total or by exclusion. Inputs with several distinct values can separate
more filters than a single value. The terminal tries to minimize the
largest group among its probes, breaking ties in favor of shorter inputs.

Suppose the caller requires changes between the key and 5 inclusive.
Here are the two questions asked in the regression.

| Input | Key | Required total | Candidates remaining |
| --- | ---: | ---: | ---: |
| `[-1,-2,5,4,6]` | −1 | 8 | 2 |
| `[-1]` | 0 | 0 | 1 |

Save each answer as an example and run the same command again with
`--examples FILE`. The second answer selects
`--sum-where '[["<=",5],[">=","key"]]'`. The `arguments` field
includes the file path for use with `start --preview`. The examples
select a candidate within the vocabulary. They become checked facts
when the generated spec and proof are verified.

The literal list can have up to four distinct signed integers, giving
up to 465 filters including comparisons against the key. Signed negative
answers and `null` are both meaningful. A `null` question with
`int32Aliases` means the remaining spellings produce the same sequence
of totals on all signed inputs. Review the proposed filter before use.

### Try the adjustments example in the SDK

Copy the [adjustments project](../examples/terminal/adjustments)
into a writable directory. The C++ function uses a scoped `for` loop,
a short-circuit `&&` test and `+=`. The planner also handles nested
conditions and a rejected range written as `x < key || x > 5` with
the addition in the `else` branch. Both comparisons must be safe to
read at the current index. The proof follows C++ short-circuit order.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/adjustments" ./adjustments
cd adjustments
theseus spec --infer-sum '[5]' --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus start --target adjustments --function adjustment_total \
  --sum-where '[["<=",5],[">=","key"]]' --examples cases.json
theseus check --target adjustments --json
```

After [review and locking](#start-with-an-existing-project), change
`<= 5` to `< 5` and use `check-change --target adjustments --expect-lock
DIGEST --from-examples --json`. With key 4 and input `[5]` the changed
function returns 0 and the approved sum is 5. The test in
`tests/terminal/adjustments.py` exercises the installed copy.

## Check whether any or all readings match

Suppose a sensor batch passes only when every reading is between the
caller’s lower limit and 5 inclusive. Is an empty batch acceptable?
That single decision distinguishes the two integer flag contracts.

| Input with key 3 | `--any-where` | `--all-where` | `--count-where` |
| --- | ---: | ---: | ---: |
| `[]` | 0 | 1 | 0 |
| `[4]` | 1 | 1 | 1 |
| `[4,6]` | 1 | 0 | 1 |
| `[4,4]` | 1 | 1 | 2 |

```cpp
int all_in_band(const int *p, int n, int key) {
    int ok = 1;
    int i = 0;
    while (i < n) {
        if (p[i] < key || p[i] > 5) ok = 0;
        ++i;
    }
    return ok;
}
```

```sh
theseus spec --infer-flag '[5]' --json
theseus start --target batch --function all_in_band --all-where '[[">=","key"],["<=",5]]'
theseus check --target batch
```

With the single literal 5 and the key, the interview starts with 156
candidates. Supply the expected answers to its questions from the
requirement using `--examples FILE`. For this band, six answers select
one candidate. The test `tests/terminal/infer_scan.py` checks the
remaining candidates against a separate Python implementation.

| Readings | Key | Answer | Candidates left |
| --- | ---: | ---: | ---: |
| `[]` | 0 | 1 | 78 |
| `[0]` | 0 | 1 | 21 |
| `[0]` | −1 | 1 | 10 |
| `[0]` | 1 | 0 | 4 |
| `[5]` | 0 | 1 | 2 |
| `[6]` | 0 | 0 | 1 |

Review the returned `arguments` before passing them to `start`.
The [five-operation scan interview](#infer-both-the-operation-and-the-filter)
remains available separately.

For an existence check, initialize the flag to 0, assign 1 on a match
and use `--any-where`. The planner proves the flag describes each
consumed prefix. Both contracts return an `int` equal to 0 or 1. Use a
single loop and a final return of the flag, or [return as soon as the
answer is known](#return-directly-from-the-loop). A C++ `bool` return
type is outside these rules.

The repository test `tests/terminal/flags.py` changes the initializer
of `ok` to 0. The empty input now returns 0 instead of 1. The archived
refutation checks that answer again after the source directory moves.

## Search unsorted data

Suppose a log contains the events `[9,-2,8,-2,5,4]` and the marker is
`-2`. Choose the result the caller needs. Every operation below accepts
the same [comparison grammar](#count-elements-matching-a-predicate)
and uses its no-match result for an empty log.

| Option | Meaning | Result | No match |
| --- | --- | ---: | ---: |
| `--find-where` | Zero-based index of the first marker | 1 | length |
| `--index-where` | First marker index with a signed result | 1 | −1 |
| `--last-index-where` | Last marker index with a signed result | 3 | −1 |
| `--last-end-where` | Offset at which to resume after the last marker | 4 | 0 |
| `--since-last-where` | Events since the last marker | 2 | length |
| `--count-where` | Number of markers | 2 | 0 |
| `--longest-run-where` | Longest uninterrupted sequence of markers | 1 | 0 |

For example, consider two functions in a translation unit listed in
the project's compilation database.

```cpp
int first_marker(const int *log, int n, int marker) {
    int i = 0;
    while (i < n && log[i] != marker) ++i;
    return i;
}

int since_marker(const int *log, int n, int marker) {
    int i = 0;
    int age = 0;
    while (i < n) {
        if (log[i] == marker) age = 0;
        else ++age;
        ++i;
    }
    return age;
}
```

```sh
hit='[["==","key"]]'
theseus spec --find-where "$hit" --json
theseus start --target first --function first_marker --find-where "$hit"
theseus check --target first
theseus start --target age --function since_marker --since-last-where "$hit"
theseus check --target age
```

For the resume offset, initialize `int end = 0;` and replace the
conditional update of `age` with `if (log[i] == marker) end = i + 1;`.
Return `end` and select `--last-end-where "$hit"`. The generated
objectives use `findIdx` on the list or its reverse. The proof checks
that the short-circuit guard reads only valid elements, or that the
accumulator describes every consumed prefix. None of these queries
requires sorted data.

### Find the first reading in a band

Use the *hit* predicate in the contract even when the loop spells out
when to skip a reading. The following search returns the first index
in the inclusive range from `key` to 5. If `key > 5`, every reading is
skipped and the result is `n`.

```cpp
int first_in_band(const int *p, int n, int key) {
    int i = 0;
    while (i < n && (p[i] < key || p[i] > 5)) ++i;
    return i;
}
```

```sh
theseus start --target band --function first_in_band --find-where '[["<=",5],[">=","key"]]'
theseus check --target band
```

The same contract works with
`for (; i < n && !(p[i] >= key && p[i] <= 5); ++i) {}`.
Keep the bounds check first. Lean checks the source evaluation order and
proves that the remaining guard is true exactly when the current reading
misses the band. Changing `> 5` to `>= 5` skips a hit on `[5]` with key
4. The returned index would be 1 instead of 0.
The repository test `tests/terminal/range_search.py` replays both the
proof and the refutation.

### Stop at the first hit with `break`

The same `--find-where` contract also works when the body starts with
`if (hit) break;`. The loop guard checks the index bound. The body tests
the positive condition directly.

```cpp
int first_in_band(const int *p, int n, int key) {
    int i = 0;
    for (; i < n; i++) {
        if (p[i] >= key && p[i] <= 5) break;
    }
    return i;
}
```

For `[9,5,4,5]` and key 4, the loop stops at index 1. Lean checks that
the hit exits both blocks and skips the increment. Every miss advances
toward the first hit or the end of the array. With a `while` loop, put the
increment after the conditional break. The rule covers a leading
`if` with a single `break` and no `else`. It does not cover a break after
an update or a nested break.

### Return directly from the loop

Use the same contracts when the loop immediately returns the answer
and the function has a fallback for exhaustion.

```cpp
int find_key(const int *p, int n, int key) {
    for (int i = 0; i < n; ++i)
        if (p[i] == key) return i;
    return n;
}

int all_in_band(const int *p, int n, int key) {
    for (int i = 0; i < n; ++i)
        if (p[i] < key || p[i] > 5) return 0;
    return 1;
}
```

```sh
theseus start --target first --function find_key --find-where '[["==","key"]]'
theseus check --target first
theseus start --target valid --function all_in_band --all-where '[[">=","key"],["<=",5]]'
theseus check --target valid
```

For `--any-where`, return 1 on a hit and 0 after the loop. The proof
evaluates the return expression while the cursor is in scope. It checks
that the pending increment and fallback are skipped on a hit, that the
remaining scopes close, and that exhaustion reaches the fallback even
on empty input. The four private slots are the three parameters and
the cursor. The accumulator version of a flag uses five slots, so
review the slot budget when changing between implementations.

Use one zero-based cursor, the length as the upper bound and a leading
`if` with a single return and no `else`. The miss path must advance by
one. The repository test `tests/terminal/early_return.py` covers both
`for` and `while`, an incorrect fallback and a skipped element.

Review the generated statement before [locking and replaying](#start-with-an-existing-project).
The default eight-way interview stays separate. Pass one explicit
predicate flag to `start` or `generate`, including when using examples.

### Choose the result on a miss

A lookup can return the length (`--find-where`) or −1
(`--index-where`) on a miss. Both return the first zero-based index on
a hit. Ask what a caller should receive on an empty array. Even if
every possible element matches, this call distinguishes the APIs.
Here −1 is a valid result. An `expected` value of `null` excludes
the call from the domain and contradicts both contracts.

For example, consider a lookup for the first reading between zero
and a caller-supplied ceiling, inclusive.

```cpp
int first_valid(const int *p, int n, int ceiling) {
    for (int i = 0; i < n; ++i)
        if (p[i] >= 0 && p[i] <= ceiling) return i;
    return -1;
}
```

Save five answers from the requirement as `lookup.json`.

```json
[
  {"xs":[0,-1], "key":0,  "expected":0},
  {"xs":[1,0],  "key":-1, "expected":-1},
  {"xs":[0,1],  "key":1,  "expected":0},
  {"xs":[-1],   "key":0,  "expected":-1},
  {"xs":[1],    "key":1,  "expected":0}
]
```

```sh
theseus spec --infer-search '[0]' --examples lookup.json --json
theseus start --target valid --function first_valid \
    --index-where '[[">=",0],["<=","key"]]' --examples lookup.json
theseus check --target valid
```

The interview explores 78 candidate filters under each miss convention.
The rows leave 42, 11, 4, 2 and finally one candidate within this family.
Inspect the signed Lean objective before passing the suggested
`arguments` to `start`. Try a late hit such as `[-2,1,1]` with ceiling
1 (answer 1) and an empty list (answer −1) as additional checks.
The proof checks the actual return on both paths for every admitted
input. See the repository test `tests/terminal/index_where.py` for
a changed fallback, a replayable witness and a native C++ test.

### Distinguish the first and last valid readings

A monitoring application can use the last valid reading even if later
entries are out of range. The caller needs its zero-based index and
uses −1 for an empty log or a complete miss.

```cpp
int last_valid(const int *p, int n, int key) {
    int last = -1;
    for (int i = 0; i < n; ++i)
        if (p[i] >= 0 && p[i] <= key) last = i;
    return last;
}
```

Start with `theseus spec --infer-index '[0]' --json`. This asks which
occurrence to return and which comparisons determine a valid reading.
Add each answer to an examples file and rerun with `--examples FILE`.
For the rule above, four answers select one of 156 candidates.

| Input | Key | Required index | Candidates remaining |
| --- | ---: | ---: | ---: |
| `[0,-1]` | 0 | 0 | 39 |
| `[-1,0]` | −1 | −1 | 8 |
| `[0,1]` | 1 | 1 | 3 |
| `[0]` | 1 | 0 | 1 |

The [lookup project](../examples/terminal/lookup) in the SDK contains
these answers and both C++ functions. Copy it to a writable directory.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/lookup" ./lookup
cd lookup
theseus spec --infer-index '[0]' --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
valid='[[">=",0],["<=","key"]]'
theseus start --target lookup --function last_valid --last-index-where "$valid" --examples cases.json
theseus check --target lookup
theseus start --target first --function first_valid --index-where "$valid"
theseus check --target first
theseus diff-query --before verification/lookup/Spec.lean --after verification/first/Spec.lean --json
```

The last command reports `query_changed` and exits with code 1.
The third example conflicts with the first-match rule. The returned
`returnWitness` is a new example, `[0,0]` with key 0, that isolates
the difference. The first-match implementation uses one fewer private
slot, so the report also gives `slotDelta` of −1.

The generated objective takes the exclusive endpoint of the last
match, converts it to an integer and subtracts one. The proof checks
each prefix of the forward loop against this definition. It needs
five private slots, including the cursor and the saved index.

A single occurrence cannot distinguish the first index from the last.
Even for an equality filter, `[x,x]` returns 0 for the first and 1 for
the last when both match. The interview, `diff-query` and
`check-change --from-boundaries` try such repeated values.
For signed 32-bit inputs, first and last searches with possibly
different filters can agree on every array only if both filters
are impossible. The repository theorem `first_last_no_mismatch_iff`
in `tests/terminal/FilterCoverage.lean` proves that the repeated
boundary probes suffice for this comparison.

## Infer both the operation and the filter

For example, save these three calls as `age.json`. Each answer is
the number of events since the latest valid reading.

```json
[
  {"xs":[-1,0], "key":1, "expected":0},
  {"xs":[1,-1], "key":1, "expected":1},
  {"xs":[1,-1], "key":0, "expected":2}
]
```

```sh
theseus spec --infer-scan '[0]' --examples age.json --json
```

Among 390 combinations of an operation and a filter, only
`--since-last-where '[[">=",0],["<=","key"]]'` remains. Inspect the
returned `objective` and `suggestedExamples`. For example, verify that
two invalid readings after a valid one should return 2. Pass the
returned `arguments` as separate arguments to `start --preview` for
the selected C++ function after review.

If several candidates fit, `scans` lists them. The CLI asks about
singletons, mixed pairs and triples at comparison boundaries, choosing the
question that minimizes the largest remaining group among the inputs
tried. Answer from the requirement and rerun. A null question means
these probes cannot separate the remaining candidates. Equivalent
spellings of a predicate stay separate. No C++ is inspected during
this interview.

When all remaining candidates use one operation and agree on the
signed 32-bit domain, `int32Aliases` suggests one spelling, preferring
a single comparison. For example, `x == key` agrees with
`x >= key` together with `x <= key`. The response still reports
`ambiguous` and keeps every alternative. Check the full mathematical
domain before using `int32Aliases.arguments`. The generated Lean
objective can also take arbitrary integers outside that range.

## Ask which run to measure

Suppose a reading is valid when it is between zero and the caller's
limit, inclusive. A log containing only one reading gives the same
answer whether the caller cares about the start, end, longest stretch
or total. The [streaks project](../examples/terminal/streaks) contains
all four implementations. Copy it to a writable directory.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/streaks" ./streaks
cd streaks
theseus spec --infer-run '[0]' --examples singletons.json --json
```

The five calls leave one predicate and four operations from 312
candidates. The CLI asks about `[-1,0,0,-1,0]` with limit 0. Each
possible answer picks a different contract.

| Answer | Requirement | Option | C++ function |
| ---: | --- | --- | --- |
| 0 | Valid entries before the first failure | `--prefix-where` | `leading` |
| 1 | Valid entries since the last failure | `--suffix-where` | `trailing` |
| 2 | Longest uninterrupted valid stretch | `--longest-run-where` | `longest_valid` |
| 3 | All valid entries | `--count-where` | `total_valid` |

For example, the trailing length tracks how long the sensor has been
back in range. Append `{"xs":[-1,0,0,-1,0],"key":0,"expected":1}` to the
JSON array in a copy named `trailing.json`. Rerun the interview, review
the objective and pass the returned `arguments` to `start`.

```sh
theseus spec --infer-run '[0]' --examples trailing.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus start --target trailing --function trailing \
    --suffix-where '[[">=",0],["<=","key"]]' --examples trailing.json
theseus check --target trailing
```

The prefix loop checks its bound before reading and stops on the
first failure. The suffix loop scans forward and resets a counter
on each failure. The Lean specification searches the reversed list
for the first failure. When all readings match, both lengths equal
the entire length, including zero for an empty log.

The repository test `tests/terminal/run_lengths.py` checks all four
functions and removes the suffix reset. With limit 0 and input
`[0,-1]`, the changed code returns 1 instead of 0. See
`run_lengths_separate` in `tests/terminal/Interview.lean` for the
four-way distinction for any matching and nonmatching pair.

## Prove the longest stretch of valid readings

How long did a sensor stay within its operating range without an
interruption? On `[0,2,4,1,0,3,4,2]` with limit 3, six readings are
valid. The longest uninterrupted stretch is `[1,0,3]`, so return 3.

Copy the [streaks example](../examples/terminal/streaks) from the SDK
to a new directory. Run these commands there.

```sh
theseus spec --infer-scan '[0]' --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus start --target streak --function longest_valid \
  --longest-run-where '[[">=",0],["<=","key"]]' --examples cases.json
theseus check --target streak --json
```

The generated objective takes the maximum matching suffix length
over all prefixes, including the empty prefix. This describes every
contiguous run. The proof infers two facts at the loop head. The
current streak describes the suffix of the consumed prefix, and the
best streak describes its longest matching slice. The result is zero
when there are no matching elements. Review the claim, then
[lock it and require replay](#start-with-an-existing-project).

Try removing the reset on negative values after locking. Use
`check-change --target streak --expect-lock DIGEST --from-boundaries --json`.
At limit 0, `[0,-1,0]` exposes the error. Expected 1, observed 2.
Single-element and two-element tests cannot distinguish counting
all valid readings from finding the longest run.

## Infer a count filter from requirements

Suppose the requirement is to count valid sensor readings up to the
caller's limit. The examples are known, but the comparisons are still
open to interpretation. Save these five cases as `sensor.json`.

```json
[
  {"xs":[-1],"key":1,"expected":0},
  {"xs":[0],"key":0,"expected":1},
  {"xs":[0],"key":-1,"expected":0},
  {"xs":[1],"key":1,"expected":1},
  {"xs":[0],"key":1,"expected":1}
]
```

```sh
theseus spec --infer-count '[0]' --examples sensor.json --json
```

The author supplies the possible integer thresholds. The key is always
available. Here the six operators and two possible right-hand operands
give 12 comparisons. There are 78 filters with one comparison or two
distinct comparisons joined by AND. These examples leave just
`[[">=",0],["<=","key"]]`. Review the meaning of both endpoints.
The search reads no C++ and never assigns a contract automatically.

* **`unique`** means only one filter in the specified family fits. Review
  `objective`, `suggestedExamples` and `coverage`. To use it, append the
  returned `arguments` array to `theseus start --target readings --function
  accepted --preview --json`. This produces the same draft as supplying
  the comparisons and examples explicitly.
* **`ambiguous`** lists the surviving `filters`. Answer `question` from the
  requirement, add the case to the examples and repeat. The checker tries
  singleton inputs at the [comparison boundaries](#review-the-boundaries-before-importing-c)
  and minimizes the largest remaining group. A null question means none
  of those inputs separates the alternatives. Different expressions can
  agree, such as equality and the conjunction of both inclusive bounds.
* **`inconsistent`** identifies the first zero-based row that eliminates
  all survivors. Compare `expected` to `possibleCounts` before widening
  the family. All of these filters accept every input. A domain exclusion
  (`expected: null`) rules them all out.

Use zero to four distinct signed 32-bit literals, giving at most 465
filters. Use `[]` to compare only against the key. Omit `--examples` to
start with a question. To specify up to four comparisons directly, use
the explicit option below. Only a checked theorem can establish the
result for the implementation.

## Count elements matching a predicate

Suppose a sensor reports negative error codes. Count every valid reading
up to and including the caller's limit. Duplicates count separately.
For instance, on `[-1, 0, 5, 5, 6]` with limit 5 the answer is 3.
The named `count-le` query would also count the error code, returning 4.

Save the requirement as `readings.json`.

```json
[
  {"xs":[-1,0,5,5,6],"key":5,"expected":3},
  {"xs":[-1,0,5,5,6],"key":-1,"expected":0},
  {"xs":[],"key":5,"expected":0}
]
```

State the predicate before importing any C++.

```sh
filter='[[">=",0],["<=","key"]]'
theseus spec --count-where "$filter" --examples readings.json --json
```

The response has `decision: explicit`. Review the generated Lean
expression `xs.countP (fun x => decide (x ≥ (0 : Int) ∧ x ≤ key))`.
The filter applies to each element. All input orders remain admissible.
Choose one to four distinct comparisons, each written as an operator
and a signed 32-bit integer or the string `"key"`. Operators are
`==`, `!=`, `<`, `<=`, `>` and `>=`. Every comparison must hold.
An inconsistent conjunction can count zero on every input. Include a
case with a positive count if the requirement calls for one.

### Use a negative threshold

Suppose the first valid temperature must be at least −5 and at most
the caller's limit. Save the following examples as `cold.json`.

```json
[
  {"xs":[-6,-5], "key":-4, "expected":1},
  {"xs":[-4,-6], "key":-4, "expected":0},
  {"xs":[-4,-6], "key":-5, "expected":2},
  {"xs":[-4,-6,-4], "key":-4, "expected":0}
]
```

```sh
theseus spec --infer-scan '[-5]' --examples cold.json --json
```

The four calls select `--find-where '[[">=",-5],["<=","key"]]'`.
A loop with `while (i < n && (p[i] < -5 || p[i] > key)) ++i;`
implements that contract when the cursor starts at zero and the
function returns it. A count can use `if (-5 <= p[i] && p[i] <= key) ++hits;`
with the same filter and `--count-where`.

In a C++ comparison, the planner can evaluate signed `int` constants
built from literals, unary minus, addition and subtraction. Each
operation must fit, even if later arithmetic would cancel an overflow.
For the minimum signed 32-bit value, use `(-2147483647 - 1)` in C++
and `-2147483648` in the JSON filter. Wider C++ literals and conversions
are outside this rule.

### Review the boundaries before importing C++

`spec` also returns `suggestedExamples`. For this filter the three rows
give the reviewer distinct questions.

| Index | Reading | Limit | Predicted count | Question |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 1 | Should zero count when it equals the limit? |
| 1 | −1 | 0 | 0 | Should a negative error code be excluded? |
| 2 | 0 | −1 | 0 | Should a valid reading above the limit be excluded? |

Each index refers to an entry in `suggestedExamples`. Look up the first
passing example in `coverage.accepted`. For each comparison,
`coverage.clauses[i].isolatedFailure` identifies a row where only that
comparison fails. Its `boundary` identifies equality with its operand
while the other comparisons hold. Several checks can share a row.

The search tries up to 68 singleton and key pairs near zero, signed
32-bit endpoints, literal thresholds and equality with the key.
`coverage.probed` records the number tried. A `null` index means that
search found no example for the question. Check for redundant or
contradictory comparisons before accepting a zero count on every case.
This is a finite check. It does not prove redundancy or impossibility.

Compare the predictions with the actual requirement. To include reviewed
rows in the locked spec, add them to the original examples file and pass
that file with `--examples`. Suggestions are never appended automatically.
Theseus computes them from the requested comparisons alone.

### Prove the implementation

For a translation unit containing the following function, use the same
filter and examples. This loop shape is covered by the read-only planner.

```cpp
int accepted(const int *p, int n, int limit) {
    int i = 0;
    int hits = 0;
    while (i < n) {
        if (p[i] >= 0)
            if (p[i] <= limit)
                ++hits;
        ++i;
    }
    return hits;
}
```

```sh
theseus start --target readings --function accepted --count-where "$filter" --examples readings.json
# Review the argument roles, statement and examples before accepting a digest.
theseus lock --target readings --json
theseus trust --target readings --expect-lock DIGEST --json
```

Use `--count-where` with `spec`, `start` or `generate`. It replaces
`--contract` and never expands the eight candidates of the automatic
interview. The checker reconstructs the filter from typed data and
requires the full generated spec to match. No user expression is run.
Proof automation can still leave goals open for unfamiliar loop shapes.

To reproduce a boundary regression, change `<= limit` to `< limit`.
Before refreshing the import, run `theseus check-change --target readings
--expect-lock DIGEST --from-examples --json`. The shrunk input is `[5]`
with limit 5. The correct count is 1 and the changed code returns 0.

## Choose from examples

Run `theseus spec --json` anywhere. It starts with the eight count
and sorted search contracts and proposes a question. Use [the signed interview](#choose-a-signed-fold-with-one-question)
for seeded extrema, sums and products, then select an explicit
`--contract`. You can also begin with examples from a
requirement or test suite. For example, save this array as `cases.json`.

```json
[{"xs":[1,2,2,3,3,3],"key":2,"expected":1}]
```

Run `theseus spec --examples cases.json --json`. The remaining candidates
are `count-lt` and `lower-bound`. The proposed input is `[0,-1]` with
key 0. If the requirement covers unordered inputs and expects 1, choose
`count-lt`. If it requires sorted input, exclude that example with
`null`. For the latter choice, the file becomes

```json
[
  {"xs":[1,2,2,3,3,3],"key":2,"expected":1},
  {"xs":[0,-1],"key":0,"expected":null}
]
```

Here `null` means the input must fall **outside** the contract domain.
Leave out unknown answers. Use the requirement as the oracle. Copying
outputs from the implementation can reproduce its mistakes in the spec.

```sh
theseus spec --examples cases.json --json
theseus start --target bounds --function lower_bound --tu search.cpp --examples cases.json --preview --json
theseus start --target bounds --function lower_bound --tu search.cpp --examples cases.json
theseus check --target bounds
```

Each example becomes a theorem in `App.Audit` in the generated spec.
Lean checks domain membership and the expected return, or proves domain
exclusion. The lock pins these facts in `Spec.lean`. Editing the original
JSON afterwards does not change the claim. The universal C++ proof still
has to pass on the full admitted domain. For each admitted example,
`Proof.lean` also proves `App.Audit.callN` with the supplied return value.
An excluded example has no such call theorem. Run `lock` and `trust`
after review as above, using `--target bounds`.

The selector tries all 120 lists of length 1 through 4 over `[-1,0,1]`
at key 0. It minimizes the largest remaining group of contracts, choosing
a shortest input on ties. Starting from all eight, at most two answers
identify a contract within this family. A unique candidate says nothing
about unlisted specifications. If several fit, generation stops before
writing files. You can supply `--contract` alongside `--examples` to select
one explicitly. All supplied examples must agree.

For a batch interview, ask about `[0,-1,-1]` and `[0,1]`, both with key
0. The two answers distinguish all eight contracts. One input can never
do that. On sorted inputs `count-lt` and `lower-bound` coincide, and on
unsorted inputs both searches exclude the input. The Lean theorems
`one_insufficient` and `two_suffice` in `tests/terminal/Interview.lean`
prove these facts about the selector's predictions. The CLI can choose
different follow-up questions as it narrows the candidates.

Use 1 to 32 objects, each with exactly `xs` (up to 16 signed 32-bit
integers), `key` (signed 32-bit integer) and `expected` (a natural number
or null for the default interview). For signed folds, expected results
are signed 32-bit integers. Null always means that the spec excludes the
input. These limits on examples leave proof obligations for all allowed
inputs.

## Queries with only a pointer and a length

A filter made entirely of literals works with either parameter order.
For example, this function finds the first invalid reading. Empty input
and an input without a negative reading both return the supplied length.

```cpp
int first_negative(int n, const int *p) {
    for (int i = 0; i < n; ++i)
        if (p[i] < 0) return i;
    return n;
}
```

```sh
printf '%s\n' '[{"xs":[],"expected":0},{"xs":[4,-2,-3],"expected":1}]' > negative.json
theseus start --preview --target invalid --function first_negative \
  --find-where '[["<",0]]' --examples negative.json --json
```

Check for roles `["length","data"]` and three private slots. The third
slot belongs to the cursor. The modeled call, counterexample search and
generated regression use the two declared arguments. The shared Lean
interface still quantifies over a logical key. With an explicit literal
filter, omitting `key` from an example records zero for this unused input.
A predicate that mentions `"key"` requires a third parameter, as do
the seeded folds, seeded transitions and named key comparisons.

## What the theorem says

For every admitted integer slice, key, runtime memory with a valid base
block index, space for the private slots and matching modeled arguments,
all modeled executions from invocation must return the requested signed
integer. Caller scopes and all prior blocks are preserved, each private
slot is retired and the segment has no rollback observations. An empty
slice needs no live cell. The statement starts after argument evaluation.
It concerns the imported definition in the C++ model. It makes no claim
about the compiled binary.

The public statement imports the translated program and the execution
model. Proof automation lives in `Proof.lean`. The read-only planner traces the
initial upper bound back to one integer argument, uses the other as key
and locates the pointer by type. It proposes an invariant and ranking
function. Lean must prove the entry, progress, each branch and exit.
The proof then converts the resulting segment into `Behavior.MustReach`.

## Check that the premises can hold together

The locked `Claim` requires a nonempty domain and, for each admitted
list and key, a memory, address and stack satisfying `callReady`.
The universal return guarantee uses that same predicate. Empty-kernel
replay of `App.result` therefore checks the witness construction itself.
For example, setting the caller's space budget to zero leaves the list
examples intact but breaks the main proof.

After locking, run `theseus audit --target bounds --json`. The
[domain judgment](ContractAudit.md) uses `App.nonempty`, which witnesses
the list/key predicate alone. Inspect `assessment.observations` too.

* `App.Audit.allCalls` proves `ReturnsOn xs key (objective xs key)` for
  **every** admitted list and key. It constructs a caller with a live
  integer block, distinct indexed cells even for equal values, and room
  for private slots. The arguments are on the stack in reverse declaration
  order for schedule `[0, 1, 2]`. The proof applies the universal clause
  of `App.result` to obtain a normal return with the caller frame preserved.
* `App.Audit.empty` takes a zero-length slice of a one-cell allocation.
  `App.Audit.duplicates` uses `[2, 2]` with key 2. Both are unconditional.
  The numbered `callN` observations use the same construction.

These are model invocations after argument evaluation. The witness
establishes that the theorem applies on a concrete caller. It gives no
reachability guarantee for the call sites in a larger application.

## Check a change in CI

Keep the reviewed target and its original digest. After editing the C++,
run this from the same configured project, before `generate --apply`.

```sh
theseus check-change --target bounds --expect-lock DIGEST --out evidence/bounds --json
```

The command reads the original query, recreates the proof from the
reviewed layout, examples and slot budget, and tries it on a fresh
translation. Your working `Proof.lean` can be unfinished. The checker
does not execute that file or use cached project objects. If the generated
proof leaves the claim open, Theseus searches for a counterexample. Only
independent replay of a theorem can settle the question.

By default one invocation tries three sources of inputs in order.

1. Run [examples stored in the spec](#shrink-a-reviewed-example), if any.
   Shrink the first normal disagreement.
2. Probe [comparison thresholds](#probe-the-thresholds-in-the-reviewed-spec)
   from the reviewed predicate, including values far from zero.
3. Check 363 [short lists and keys](#find-a-counterexample-after-a-source-edit),
   starting with the empty list.

The search runs once against the fresh translation. It stops at the
first candidate or incomplete execution. A fault or spent fuel budget
leaves the result inconclusive. When reading `search: "auto"`, inspect
`phases` for the attempts that actually ran. Each row gives `search`,
`pairs`, `tested`, `excluded` and `reason`. The top-level `pairs` includes
all planned phases. The other two counts sum the phases reached. The
same pair can occur in more than one phase. Shrink attempts count
separately under `origin`. An automatic witness need not be shortest.

Choose just one strategy with `--from-examples`, `--from-boundaries` or
explicit `--values` or `--max-length`. For example, `--max-length 4` alone
selects the original 363 pairs. `--fuel` applies to each modeled call
and preserves the automatic selection.

| Status | Exit | Action |
| --- | --- | --- |
| `verified` | 0 | The new translation satisfies the original spec. Review the source change and new lock. |
| `refuted` | 1 | Use `witness` and the optional `operatorChanges` hints to reproduce the disagreement. |
| `inconclusive` | 2 | Read `reason` and any `proofAttempt.diagnostics` or `failure`. Extend the proof or the search. |
| `stale`, `unsupported` or other errors | 1 | Check the baseline, tools and inputs before drawing a conclusion. |

For either settled result, `reviewedLock` identifies the original
agreement and `lock` identifies the statement proved about the current
`translation`. Check `boundary.profile` and `trust.replay` for
`semantic` and `empty-kernel`. On refutation the statement records
the exact mismatch. On success the spec is byte-identical to the original.
The command leaves the old lock and import in place. It establishes a
property of the current code, without assuming the previous code was correct.

Omit `--out` for a disposable check. Otherwise supply a fresh directory
per run. Replay the resulting bundle with `theseus trust --target bounds
--bundle evidence/bounds --expect-lock NEW_DIGEST`, using the returned
`lock`. Check the bundle's statement before approving that digest. A
successful replay of a **refutation** still means the code fails its query.

The [search limits](#find-a-counterexample-after-a-source-edit) apply only
to the counterexample phase. Use `counterexample` to skip the positive
proof attempt and search directly. Its exit convention is different.

### Try an agent proof in a separate file

When the generated proof fails, save the JSON response as `attempt.json`.
Read `proofAttempt.diagnostics` and any reported goals. For an
`inconclusive` result you can extract the exact script, edit the copy
and try it against the same reviewed statement.

```sh
jq -ej '.proofAttempt.script | strings' attempt.json > proposal.lean
# Edit proposal.lean, keeping the import of Spec and the type of App.result.
theseus check-change --target bounds --expect-lock "$DIGEST" \
  --proof proposal.lean --out evidence/proposal --json
```

Use one file that imports `Spec` and any needed SDK modules. Theseus
compiles it as `Proof.lean` in a temporary directory with the fresh import
and original spec. It leaves the target's proof alone. **Review scripts
before running them.** Lean metaprograms can perform I/O. The temporary
directory provides no sandbox.

`proofSource` (`generated` or `file`) and `proofHash` (SHA-256) describe
the attempted positive proof. The reviewed lock still pins the agreement.
On `verified`, the returned `proof` and exported `Proof.lean` contain the
successful script. On `refuted`, both contain the independent proof of the
mismatch. The failed positive script and its feedback stay under
`proofAttempt`. Its `phase` distinguishes `elaboration` errors from
`audit` errors such as a missing `App.result` or an unapproved assumption.
Audit diagnostics refer to the generated checker. Fix the declaration in
the proposal. Treat this feedback as editing guidance only.

### Compare several proof candidates

To try multiple approaches to the same open theorem, supply the paths
of one to eight trusted scripts as a JSON array. Use `--proofs` in place
of `--proof` on either `check-change` or `check-query`.

```sh
theseus check-change --target bounds --expect-lock "$DIGEST" \
  --proofs '["first.lean","second attempt.lean","manual.lean"]' \
  --out evidence/attempts --json
```

Paths are relative to the command's working directory unless absolute.
The checker reads all scripts first. A missing file stops the run. Trials
share the initial translation and statement compilation. Each runs in a
fresh module directory with copies of only that import and spec. This
keeps failed proof objects out of other attempts. Lean code can still
perform I/O. Use the same trust precautions as for a single script.

The checker tries every script in order. Inspect `proofAttempts` for the
file name, script, SHA-256, diagnostics, phase, and `elapsedMs` of each
trial. A `checked` trial has passed a local audit. The first passing
candidate is rebuilt and replayed independently. On `verified`, the
zero-based `selectedProof` identifies that row and the exported
`Proof.lean` contains that script. A replay failure stays inconclusive.

If all candidates fail, Theseus runs one counterexample search. A
`refuted` response carries a separate negative proof and no selected
positive script. A file change detected during the run prevents export.

## Run from CTest

These examples use [CTest 3.20 or newer](https://cmake.org/cmake/help/v3.20/manual/ctest.1.html)
for `--test-dir`. The installed SDK provides two CMake functions and an optional project
include. All register tests with the label `theseus`. Only a verified
theorem passes.

### Add tests without editing CMakeLists.txt

Use the [SDK include](../lib/cmake/Theseus/TheseusTests.cmake) for
one packed query and one or more selected definitions in the same
translation unit. Configure a separate build with the application's
usual flags. Set `SDK` to the installed prefix, `QUERY` to the full
package path and `DIGEST` to the independently approved query digest.
For the [demo](#try-a-proof-and-a-counterexample-in-one-run), run from
`my-first-proof/application` with `QUERY` pointing to the file one
directory above it.

```sh
cmake -S . -B ../contract-build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 \
  -DCMAKE_PROJECT_Readings_INCLUDE="$SDK/lib/cmake/Theseus/TheseusTests.cmake" \
  -DTHESEUS_QUERY="$QUERY" -DTHESEUS_LOCK="$DIGEST" -DTHESEUS_TU=readings.cpp \
  '-DTHESEUS_FUNCTIONS=inclusive(const int *, int, int);strict(const int *, int, int)'
ctest --test-dir ../contract-build -L '^theseus$' --no-tests=error --output-on-failure
```

The demo deliberately fails the second test. Inspect the witness at
zero. Run `ctest --test-dir ../contract-build -N -V` to inspect the
selected commands. To check a single function, supply just its signature.
Use `match-query` first when unsure of a spelling. The test names include
the one-based selection position so overloads have distinct names.

Replace `Readings` with the exact top-level name from `project(...)`.
[CMake's project include](https://cmake.org/cmake/help/latest/variable/CMAKE_PROJECT_PROJECT-NAME_INCLUDE.html)
runs for that name. A typo can skip the include, so keep `--no-tests=error`
and verify the expected test names. Preserve existing include hooks.
If the project already relies on one, the explicit registration below
may be more appropriate.

The include enables testing and compilation database export. Use Ninja
or a Makefiles generator and build any generated inputs first. Paths are
relative to the top-level source directory unless absolute. Omit
`THESEUS_TU` for an unambiguous build. Set `THESEUS_ENTRY` to a zero-based
compilation database index if needed. These checks leave the query and
application files alone. CMake stores the options in the build cache.

### Use a portable requirement on a new build

For a fresh CI checkout, [pack the reviewed requirement](#reuse-a-reviewed-query-in-another-project)
once. Place `counts.query.json` under `contracts/` in the receiving
project. Supply the separately approved digest to the CI job. Add the
following to the receiving project's top-level `CMakeLists.txt`.

```cmake
enable_testing()
find_package(Theseus CONFIG REQUIRED)
theseus_check_query(counts
  FUNCTION "hits(const int *, int, int)"
  QUERY "contracts/counts.query.json"
  LOCK "${REVIEWED_LOCK}"
  TU "search.cpp"
  COMPILE_COMMANDS "${CMAKE_BINARY_DIR}/compile_commands.json")
```

```sh
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 \
  -DCMAKE_EXPORT_COMPILE_COMMANDS=ON -DCMAKE_PREFIX_PATH="$SDK" \
  -DREVIEWED_LOCK="$DIGEST"
ctest --test-dir build -R '^theseus[.]counts$' --no-tests=error --output-on-failure
```

Here `counts` only names the CTest test. `FUNCTION` selects the local
declaration. `TU`, `COMPILE_COMMANDS` and the zero-based `ENTRY` are
optional when the compilation database selection is unambiguous.
`WORKING_DIRECTORY` defaults to `PROJECT_SOURCE_DIR`. The helper
resolves relative paths to the package, translation unit and database
from that directory. See the [check-query rules](#check-a-fresh-checkout-without-registering-a-target)
for the scope of the resulting theorem and how to save a bundle.

### Enforce a registered target's build settings

Start with the reviewed
`bounds` target above. In the application's top-level `CMakeLists.txt`,
register the check next to the existing tests.

```cmake
enable_testing()
find_package(Theseus CONFIG REQUIRED)
if(DEFINED REVIEWED_LOCK)
  theseus_check_change(bounds LOCK "${REVIEWED_LOCK}")
endif()
```

Use the same compiler and build directory as the reviewed project.
Set `SDK` to the installed SDK prefix and `DIGEST` to the separately
reviewed digest. Keep the project files in place for the test.

```sh
cmake -S . -B build -DCMAKE_PREFIX_PATH="$SDK" -DREVIEWED_LOCK="$DIGEST"
ctest --test-dir build -L '^theseus$' --no-tests=error --output-on-failure
```

The conditional lets a developer configure the build before the first
lock exists. The CI job should require the digest. `--no-tests=error`
prevents an empty selection from passing. The package registers
`theseus.bounds` with label `theseus`. It calls the CLI from that SDK
and works in `PROJECT_SOURCE_DIR` by default. Use `WORKING_DIRECTORY dir`
to select a different Theseus project root.

To rerun a [reviewed proof file](#try-an-agent-proof-in-a-separate-file)
in CI and probe thresholds on failure, replace the registration above with

```cmake
theseus_check_change(bounds LOCK "${REVIEWED_LOCK}"
                     PROOF "proofs/bounds.lean" FROM_BOUNDARIES)
```

The proposal path is relative to the test working directory unless
absolute. Only use trusted Lean files. Omit `PROOF` to regenerate the
script. Select either `FROM_BOUNDARIES` to
[probe the thresholds](#probe-the-thresholds-in-the-reviewed-spec) or
`FROM_EXAMPLES` to [shrink reviewed examples](#shrink-a-reviewed-example).
Omit both for the automatic sequence used by `check-change`.

Only a checked positive theorem passes. The CTest command neither
creates a lock in your project nor refreshes it. To save a refutation
bundle, rerun `check-change` with `--out`. The original lock records
absolute paths and compiler settings. A fresh machine or relocated
checkout may require a new review. Never replace the reviewed digest
automatically to clear a stale result.

## Find a counterexample after a source edit

Use the reviewed `bounds` lock above. In a disposable checkout, replace
`data[mid] < key` with `data[mid] <= key` in `lower_bound`. Keep the original
target files in place. **Run this before `generate --apply`**.

```sh
theseus counterexample --target bounds --expect-lock DIGEST --json
```

The first three calls have empty input. The next call demonstrates the
error. Here is a projection of the response.

```json
{
  "status": "counterexample",
  "tested": 4,
  "excluded": 0,
  "witness": {"xs": [0], "key": 0, "expected": 0, "observed": 1},
  "trust": {"replay": "empty-kernel"}
}
```

Theseus checks the reviewed statement and original import, then translates
the current declaration with the pinned build settings. It uses the original
argument order, domain and objective, including any checked examples. The
changed function may have a different loop shape. No native C++ is run.
Use the same SDK and an unmodified generated query spec. A custom Lean
definition could depend on the imported program and change meaning with it.

The default `counterexample` search enumerates 363 list/key pairs in increasing list length.
It applies `allowed` first, counting skipped inputs in `excluded`. For a
sorted query, a full pass tests 105 inputs and excludes 258. Customize
the search with `--values '[-3,4]'` (both elements and keys), `--max-length 3`
and `--fuel 512` (model steps per call). The defaults are `[0,-1,1]`,
length 0 through 4 and 512 steps per call. Window searches and queries
for the start of an optimal window default to 1024 steps. An explicit
`--fuel` overrides either default. Use 1–16 distinct signed 32-bit values,
a maximum length of 0–8, at most 10,000 pairs and 1–2,048 steps.

* **`counterexample` (exit 0)** means the changed translation violates
  the query. A separate Lean proof constructs a valid call, checks the
  expected value and execution trace, then derives a contradiction with
  the universal return obligation. Independent kernel replay must succeed.
  The original `lock` identifies the reviewed requirement. The new
  `refutationLock` binds the refutation on the changed `translation`.
  `operatorChanges` compares matching syntax paths and can help locate a
  change. The proof makes no causal or minimality claim about the edit.
* **`inconclusive` (exit 2)** means no refutation was verified.
  `no_mismatch` covers only this finite search. The first fault, termination
  without a normal return or exhausted step budget stops the search.
  Tool timeouts and failed candidate proofs also leave the question open.
  Never use this status to approve a change.
* **`stale` (exit 1)** means the lock, inputs, build or tools have drifted.
  Restore the reviewed files and check the selected translation unit.
  An unsupported contract or an invalid request also exits 1.

The search finds a shortest failing list within its alphabet when it
can evaluate all earlier calls. Only the concrete mismatch is proved.
Check the repaired code with `trust` against the reviewed digest after
restoring the original source. A different implementation needs its own
reviewed import and lock.

### Probe the thresholds in the reviewed spec

If the requirement counts values between 42 and the key, changing
`p[i] >= 42` to `p[i] > 42` passes every default probe. The default
alphabet never reaches 42. For the locked `--count-where` predicate
`[[">=",42],["<=","key"]]`, try the comparison boundaries directly.

```sh
theseus counterexample --target readings --expect-lock DIGEST --from-boundaries --json
```

This finds `[42]` with key 42, expected 1 and observed 0, even with
no examples in the spec. The checker takes thresholds from the reviewed
predicate and checks that the candidate belongs to the resulting set.
The same independent replay is required for a refutation.

The response reports `search: "boundaries"` and the number of `pairs`.
The first probes are singletons. Values include 0, −1, 1, both signed 32-bit
endpoints and each literal and its neighbors. Keys include 0, the element
and its neighbors. Duplicates and out-of-range values are skipped. Named
queries compare only with the key, so they add no literals. There are
at most 68 singleton probes. For order-sensitive scans, the search then
tries two-element inputs with a hit and miss at the same key in both
orders when available. Longest-run probes also try a hit, miss and hit.
For seeded extrema, the search includes nonzero seeds on the empty list
and pairs in both orders. For seeded sums, probes include mixed signs,
cancellation and boundary seeds. Product probes include a zero before
and after an overflowing factor. The search skips values outside the
domain, including intermediate overflow. It can still miss differences. A clean
search remains `inconclusive`.

Use this option with either `counterexample` or `check-change`. Omit
`--from-examples`, `--max-length` and `--values`. The positive proof
attempt in `check-change` still targets the full reviewed domain.

### Shrink a reviewed example

The default alphabet misses special values such as 42. If a query was
created with `--examples`, try the cases embedded in the reviewed spec.
For example, a `count-equal` requirement might include this case.

```json
[{"xs":[42,-7,3,42,42],"key":42,"expected":3}]
```

If an edit skips counting when `key == 42`, all 363 default probes still
agree with the spec. To search the locked cases instead, run

```sh
theseus counterexample --target hits --expect-lock DIGEST --from-examples --json
```

Theseus tries the original rows in order, skipping excluded inputs.
On the first disagreement it keeps the key and tries removing one
element at a time from the left. Each accepted deletion must stay in
the domain and give a normal return different from the **recomputed**
objective. It restarts at the left after each successful deletion.
Here the example shrinks to `[42]` and the expected result changes from
3 to 1. The model returns 0. The final proof checks that smaller call.

The response's `origin` records the zero-based sample index, original
list and key, and number of deletion attempts. These are search diagnostics.
`tested` and `excluded` count original rows only. A fault or exhausted
budget during a deletion leaves the previous candidate intact. Greedy
deletion need not find the shortest possible list. The original JSON file
is never read, so editing it cannot change the search.

Both `counterexample` and `check-change` accept `--from-examples`, `--fuel`
and `--out` together. Omit `--values` and `--max-length` in this mode.
With `check-change`, the positive proof still covers the whole domain.

### Add the failing case to a C++ suite

A verified mismatch from either command includes `regression_cpp` in
the JSON. It defines a small predicate taking a function pointer. For
the strictness error on `[0]`, the generated code is

```cpp
inline bool theseus_regression(int (*query)(const int*, int, int)) {
    const int xs[] = {0};
    return query(xs, 1, 0) == 0;
}
```

Place the predicate in the test translation unit and pass the selected
function, for example `if (!theseus_regression(lower_bound)) return 1;`.
It compares against the **expected** result. The same test should fail
on the changed code and pass after a correct repair. The generator
respects the reviewed parameter order. Empty input uses a one-element
backing array with length zero. Rename the predicate when keeping several
cases in one file.

Theseus does not run the snippet. The [model boundary](Trust.md) still
applies. Review the native invocation and its preconditions before
running it. The C++ snippet and the JSON search diagnostics are outside
the proof bundle.

### Keep the proof with a review

For a reproducible report, add `--out` to the search. Choose a new directory.
Save the resulting `refutationLock` separately from the bundle. The first
command takes the original digest. The second takes the **new** digest.

```sh
theseus counterexample --target bounds --expect-lock DIGEST --out evidence/bounds --json
theseus trust --target bounds --bundle evidence/bounds --expect-lock REFUTATION_DIGEST --json
```

Only a verified counterexample produces a directory. Existing directories
are refused. Inspect the five files together.

* `Imported.lean` and `source.json` describe the changed translation and
  its build. The original target remains untouched.
* `Spec.lean` names the original predicate `Expected`. The new `Claim`
  requires its negation **and** the precise input, key, expected value and
  unequal normal return reached from a valid call. Check the original
  digest comment and compare the predicate against the reviewed spec.
* `contract.lock.json` pins this stronger statement and translation.
  `Proof.lean` supplies the proof. A replacement proof would still have
  to establish the same witness.

The second command retranslates the live C++. After a fix, it should
report `stale` for the old bundle. Use [replay-query](#check-archived-evidence-against-a-reviewed-query)
to compare the archived result with the approved query. To check the archived model on its own,
run the following from the matching installed SDK. Supply an absolute
bundle path and the saved refutation digest.

```sh
LEAN_PATH="$PWD/lib/lean" lean --run scripts/Trust.lean /path/to/evidence/bounds REFUTATION_DIGEST
```

This [independent replay](Trust.md#review-a-statement-and-replay-its-proof)
checks the archived Lean program, statement and proof. It makes no claim
about the current source tree. Search counts and edit hints remain
diagnostics outside the theorem.

## Proving a for loop in place

The same contracts apply to a single C++ `for` loop. For example, pass
`--contract count-equal` for this implementation.

```cpp
int count_equal(const int *p, int n, int key) {
    int count = 0;
    for (int i = 0; i < n; ++i)
        if (p[i] == key) ++count;
    return count;
}
```

The five private slots include the three arguments, `count` and the
loop-local `i`. The proof closes the body scope, executes the increment
on each continuing path and checks progress before retesting the guard. Returning
the cursor instead requires an outer declaration, as in
`int i = 0; for (; i < n && p[i] != key; ++i) {} return i;` with
`--find-where '[["==","key"]]'`. That case uses four slots.

The planner handles `++i`, `i++`, `i += 1` and `i = i + 1` as standalone
updates. A use of the old value inside `p[i++]` is outside this rule.
Both forms of increment must fit a signed integer.

The repository test `tests/terminal/for_loop.py` also checks a trailing
count, a longest run and a seeded maximum. Changing just the first loop's
increment to `i = i + 2` skips the second hit in `[1,1]` for key `1`.
The locked examples let `check-change --from-examples` prove a return of
`1` where the contract expects `2`.

## Agent recovery

- Use an `int` return, one `const int*`, a length and an optional key or seed
  (by-value `int` parameters in any order). The planner targets a strict variable comparison in
  a single `while` or `for` loop, integer locals and a final returned local
  or a [leading conditional return](#return-directly-from-the-loop).
  For `unsupported`, inspect the reason and use plain `generate` for a
  manual proof when the shape is outside this fragment.
- A new target gets an editable pair. An identical `generate --contract`
  rerun returns `created: []`. A partial or modified pair yields `conflict`. Keep
  editing it or choose another target. To refresh a changed translation,
  review the diff and run `generate --apply` separately.
- On a failed proof, read `diagnostics` and the proposed invariant and
  script in `proposals` from `check --json`. The planner can fail on
  correct programs. Keep the reviewed claim fixed while debugging.
  An open obligation alone establishes no counterexample.
