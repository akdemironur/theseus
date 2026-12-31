# Terminal protocol v1

Use [the quickstart](Terminal.md) to install and start a project. All project
commands run at its root. Run `theseus --help` to discover both command
families. The existing interpreter and `theseus import` keep their own syntax.

## Discover named contracts

Run `theseus catalog --json` in any directory. It returns `suggestions`,
a `count` and a `contracts` array. The list covers 46 keyed queries, 46
queries without a key and 34 in-place transforms. Filters parameterized
by user-supplied constants are separate. No compilation database is needed.

Each entry includes `name`, `family`, `profile`, `requiresKey`, an optional
`keyRole`, `domain` and `objective`. Append the two `arguments` to `spec`,
`start` or `generate` to select it directly. To try selection by example,
pass `interview` and the `suggestedExamples` array to `spec`.

```sh
theseus catalog --json | jq -e '.contracts[] | select(.name == "rotate-left") | .suggestedExamples' > turn.json
theseus spec --infer-transform --examples turn.json --json
```

The round-trip test in `tests/terminal/catalog.py` checks that each batch
uniquely selects its own contract. These examples illustrate the contract.
Review the domain and outputs against the independent requirement before
accepting them. A query's null answer excludes that input. A void
transform's null answer indicates a normal return with the buffer in
`after`. Only verification checks a concrete implementation.

### Rank candidates across a project

Run `theseus catalog --project --compile-commands build/compile_commands.json --json`
at the project root. Omit the path if exactly one default database exists.
The scan writes no targets and returns `status: "candidates"` with
`scope: "project"`.

- Check `complete` first. A partial scan still exits successfully. Each
  failed entry has an index, file, status and message in `units`.
  `failed` counts these entries. An unreadable or structurally invalid
  database fails the command.
- Each successful unit lists its `build` digest, `count` of definitions,
  `compatible` count and `skipped` definitions with reasons. Project totals
  sum the successful entries. A declaration can have several tasks when
  compiled under different flags or included by several units. The
  [Clang compilation database format](https://clang.llvm.org/docs/JSONCompilationDatabase.html#format)
  allows several commands for the same source.
- `tasks` contains one row per supported layout. `entryIndex` points into
  `units`. The planner's loop path count (`symbolicPaths`) and private slot
  count (`slots`) determine the order, then source location, signature and
  build index break ties. Rank starts at one. Early exits can have separate
  obligations, so rank does not predict proof success.
- Run the selected row's `argv` and supply answers from the requirement.
  Use its suggested `target` and append `previewArguments` to
  `theseus start --target NAME --examples FILE --json`. Review the statement,
  then remove only `--preview` to register it and run `theseus check --target NAME`.
  The name is a suggestion, with no reservation until registration.

The multi-configuration regression in `tests/terminal/catalog_project.py`
takes a header definition through this workflow, including a Lean check.

### Start with examples instead of a function name

Run `theseus catalog --project --examples cases.json --json` to filter
the tasks. Theseus asks the same interview as `spec` before reading the
C++ build. Use a single kind of example throughout the file.

| Fields on every row | Interview |
| --- | --- |
| `xs`, `expected` | `--infer-slice` |
| `xs`, `key`, `expected` | `--infer-keyed` |
| `xs`, `after`, `expected`, optionally `key` | `--infer-transform` |

Read `requirement.decision` and `requirement.candidates`. The project
totals remain unchanged. `matched` counts only the tasks whose layouts fit
one or more remaining contracts. Each lists its `matchingContracts`.
This filter neither runs the code on the examples nor guesses its behavior
from names. If the examples are ambiguous, answer `requirement.question`
and repeat the scan. Inconsistent examples fail before the scan.

On a unique choice, each task includes `trialArgv`, an argument vector for
`start --preview --check` with the explicit contract, example path and build
pin. Run it in the same directory and recheck the displayed examples. The
regression in `tests/terminal/catalog_examples.py` gives the misleading
name `count_equal` to an implementation that counts smaller values. Its
proof fails while the same requirement checks for a function named `hits`.

### Try a requirement across several definitions

```sh
theseus catalog --project --examples cases.json --try 4 --json
```

A positive `--try N` runs a fresh Lean check on the first N matching tasks
in rank order, or all matches if fewer. The interview must resolve uniquely
before the scan. Otherwise an ambiguous interview exits 1 with
`ambiguous_contract` and a `question`. All trials use the same parsed
requirement. Each candidate has its own build, parameter roles and local
slots. Theseus never registers the temporary targets.

Check `attempted` and `checked`, then inspect `tasks[].trial.status`.
Unattempted tasks omit `trial`. A proof error can include `module` and
`diagnostics`. It does not establish a counterexample. A completed scan
returns `candidates` with exit 0 even when no proof checks. The `failed`
and `complete` fields refer only to build entry discovery.
Use `trialArgv` for the full statement and proof of a promising task.
Review it before registering, locking and verifying.

### Find a starting point in a C++ file

In a project with a compilation database, run
`theseus catalog --tu src/readings.cpp --json`. Use `--compile-commands PATH`
and `--entry INDEX` to disambiguate the build. The command reads the unit once
with Clang, checks each concrete definition and creates no target. It returns
`status: "candidates"`, the selected `entry`, total `count`, number
`compatible` and a `candidates` array. A declaration with no body is skipped.

- Each row identifies the function by `signature`, `file` and `line`.
  When `supported` is false, inspect `reason` (`signature` or `layout`)
  and `message`. A skipped definition may still admit a manual proof.
- Supported rows include `family`, `profile`, `roles`, `slots` and the names of
  `contracts` in the interview for this signature. Read `argv` as an argument
  vector for `theseus spec`. Answer from the requirement. Choose between
  alternatives by their domain, return convention and effects.
- To preview one candidate, start with
  `theseus start --target NAME --examples FILE --json` and append the
  row's `previewArguments` as separate arguments. These include `--preview`,
  the interview selector, the full signature and the build selection.
  The mixed-unit test in `tests/terminal/catalog_source.py` exercises this
  even when five functions share a name.

Keep the generated `--expect-build DIGEST` in source-bound commands, including
when removing `--preview` to register a target. The digest covers the build
evidence for the selected unit, including the compilation database, compiler,
flags and dependencies. A changed build returns `stale` before translation if
the entry is still selectable. Rerun discovery and review the new selection.
A source-bound transform interview also returns `source.build` and pins its
preview. Pure query interviews take no build options. The build pin does
not establish correctness or replace a reviewed proof lock.

Compatibility covers translation and loop layout. It says nothing about
whether a function implements a particular contract. Recheck the selected
build and review the generated statement before locking.

### Check a preview before registration

Pass `--check` with `start --preview` for a fresh Lean check of the imported
code and the displayed spec and proof. The checker uses temporary files
without creating a target or reading or writing the project's proof cache.
For example, in the [crossing project](../examples/terminal/crossing)
after configuring CMake, try

```sh
theseus start --target exact --function prefix_eq --contract prefix-eq --preview --check --json
```

On success the top-level status is `preview` and `check.status` is `checked`.
On failure inspect the top-level status and any `message`, `module` and
`diagnostics` as for `check`. A timeout can return only `budget_exhausted`
and a message. The temporary project cannot be resumed. No lock or independent
kernel replay is issued. To register after review, remove both `--preview`
and `--check`, keeping the build pin, selector and examples.

## Commands and decisions

For a machine response, add `--json` to a project command. `--detail` also
prints the full JSON. Help is text. Read exactly one UTF-8 JSON object on
stdout except for a session, which uses one object per line. Check `schema`
and `status` first. Reject unknown major versions, ignore extra fields and
treat unrecognized statuses as inconclusive. Example of a complete exchange
before initialization, with the SDK already provisioned.

```sh
theseus inspect --json
```

```json
{"message":"Run theseus init from the application root","schema":"theseus.project/v1","status":"missing_input"}
```

Run `theseus doctor --json` first. Require `ready` and, for a distribution,
`installed: true`. Its `commands` and `session` arrays advertise operations.
It checks the Lean pin, executable paths, Clang target, `sha256sum`, `diff`,
`timeout` and importability of the modules used by the examples. It cannot
check every project dependency. The SDK installation
command is `theseus install NEW_DIRECTORY [--with-model-laws]` from the built
binary. The [optional library](Terminal.md#include-standalone-model-theorems)
must be built before installing it.

Here are the decision fields for the [search starter](Terminal.md). The JSON
examples are projections, with local paths and long identities abbreviated.
Obtain actual names, IDs and fingerprints from the current response.

| Command after `theseus` | Example fields | Next action |
|---|---|---|
| `spec --examples cases.json --json` | `{"status":"suggestions","decision":"ambiguous","candidates":["count-lt","lower-bound"],"question":{"xs":[0,-1],"key":0}}` | Use an answer from the requirement to [resolve the ambiguity](QueryContracts.md#choose-from-examples). No project required. |
| `start --target hits --tu search.cpp --function count_equal --contract count-equal --preview --json` | `{"status":"preview","spec":"…","proof":"…"}` | Review the [generated files](QueryContracts.md). Remove `--preview` to pin the build entry, select the declaration and write the new target. Existing names return `conflict`. |
| `pack-query --target hits --expect-lock DIGEST --out counts.query.json --json` | `{"status":"packed","review":"statement-only","reviewedLock":"…","path":"…"}` | Save the reviewed statement, translation and source receipt. Choose a fresh file and keep the approved digest separately. |
| `diff-query --before Spec.lean --after proposed.lean --json` | `{"status":"query_changed","scope":"spec-only","domain":"narrower","changes":["domain","objective"]}` | [Review spec drift](QueryContracts.md#catch-a-change-in-the-requirement-before-proving-it). Only identical generated specs give `query_unchanged` and exit 0. |
| `replay-query --from-query counts.query.json --expect-lock DIGEST --bundle evidence/hits --expect-bundle-lock NEW_DIGEST --json` | `{"status":"refuted","scope":"archived-model","reviewedLock":"…","lock":"…","trust":{"replay":"empty-kernel"}}` | [Replay the archived result](QueryContracts.md#check-archived-evidence-against-a-reviewed-query) against the original requirement. Only `verified` exits 0. A replayed refutation exits 1. |
| `match-query --tu search.cpp --from-query counts.query.json --expect-lock DIGEST --json` | `{"status":"candidates","compatible":2,"candidates":[{"match":true,"reason":"compatible","argv":["theseus","check-query","…"]}]}` | [Find matching definitions](QueryContracts.md#find-functions-that-fit-the-query). Select by signature and run the supplied argument vector to check behavior. |
| `check-query --function hits --from-query counts.query.json --expect-lock DIGEST --json` | `{"status":"verified","selectionMode":"local","reviewedLock":"…","lock":"…","trust":{"replay":"empty-kernel"}}` | [Check a fresh checkout](QueryContracts.md#check-a-fresh-checkout-without-registering-a-target). Select the local definition directly. No registered target is needed. |
| `start --target fresh --function hits --from-query counts.query.json --expect-lock DIGEST --preview --json` | `{"status":"preview","review":"statement-only","reviewedLock":"…","originalTranslation":"…","translation":"…"}` | [Reuse a reviewed query](QueryContracts.md#reuse-a-reviewed-query-in-another-project) from a file or directory. Omit `--preview` to generate the new target. Review its local lock separately. |
| `init --json` | `{"status":"initialized","entry":{"index":0,"flags":["-std=c++20"]}}` | Check `database`, `directory`, `file`, `argv` and effective `flags` inside `entry`. |
| `init --tu search.cpp --json` | `{"status":"ambiguous","choices":[{"index":0},{"index":1}]}` | On a multi-build project use `init --compile-commands PATH --entry 0` after reviewing that row. |
| `inspect --json` | `{"status":"candidates","candidates":[{"qualified":"lower_bound"}]}` | Select by `signature`. Ambiguous and missing declarations need an explicit choice or a compiled instantiation. |
| `inspect --target search --function 'lower_bound(int const*, int, int)' --json` | `{"status":"selected","signature":"lower_bound(const int *, int, int)","result":"int","receiver":null}` | Inspect parameters, owner, file, line, included and excluded definitions, layouts and translation. |
| `generate --json` | `{"status":"generated","created":["Spec.lean","Proof.lean"]}` | Read `choices`, check the memory bindings and supply the intent. |
| `generate --contract count-equal --json` | `{"status":"generated","contract":{"name":"count-equal","roles":["data","length","key"],"slots":5}}` | Review [the domain, objective and parameter roles](QueryContracts.md). Run `check`, then `lock` and `trust` for the reviewed statement. |
| `lock --json` | `{"status":"locked","lock":"…","statement":["…"]}` | Compare the statement, model and spec with the request. Preserve the lock separately for evaluation. |
| `goals --json` | `{"status":"open","module":"Proof","goals":[{"id":"G","target":"Claim program"}]}` | Use the latest ID at a `cpp_inspect` checkpoint. Read `diagnostics` even when there are no checkpoints. |
| `explain G --json` | `{"status":"context","goal":{"path":[],"phase":"proof"}}` | Inspect binders, premise, guards and ownership. |
| `suggest G --json` | `{"status":"suggestions","typeMatches":[{"name":"App.correct","status":"type_match"}],"untried":["unfold Claim","assumption","rfl"]}` | Inspect `examples` and `imports`. Request session trials for checked premises. |
| `check --changed --json` | `{"status":"checked","profile":[{"module":"Imported","action":"cached"}]}` | Inspect all rows. Use `check --fresh` to disable object reuse. |
| `profile --json` | `{"profile":[{"module":"Proof","action":"elaborated","dependencies":["Spec"]}]}` | Inspect dependency fingerprints, changed inputs, costs and `steps`. Dependencies may also include Init. |
| `verify --target search --json` | `{"status":"verified","theorem":"App.result : App.Claim App.program","replayed":["Imported","Spec","Proof","TerminalAudit"]}` | Match the source, lock and named theorem. Inspect the audit. |
| `trust --target validator --expect-lock DIGEST --json` | `{"status":"verified","boundary":{"profile":"semantic"},"trust":{"replay":"empty-kernel"}}` | Require a [semantic contract](Trust.md), the supplied lock and independent replay of the proof dependencies. |
| `check-change --target bounds --expect-lock DIGEST --json` | `{"status":"refuted","reviewedLock":"…","lock":"…","trust":{"replay":"empty-kernel"}}` | [Check a change in CI](QueryContracts.md#check-a-change-in-ci). Accept only `verified`. Use the new `lock` for replay of a positive proof or refutation. |
| `refute-transform --target compact --expect-lock DIGEST --json` | `{"status":"counterexample","witness":{"xs":[-2],"key":-2,"kind":"cell","index":0,"expected":[-2],"observed":7},"refutationLock":"…","boundary":{"profile":"library"}}` | [Refute a mutable call](#mutable-counterexamples) before refreshing the import. |
| `counterexample --target bounds --expect-lock DIGEST --json` | `{"status":"counterexample","witness":{"xs":[0],"key":0,"expected":0,"observed":1},"refutationLock":"…","trust":{"replay":"empty-kernel"}}` | Before refreshing a changed import, [search the reviewed query](QueryContracts.md#find-a-counterexample-after-a-source-edit). Require independent replay of the refutation. |
| `replay --json` | `{"status":"stale","diff":"…"}` | For changed source, review `generate` then `generate --apply`. Compare `lock` before `lock --update-source`. Replay again. |
| `audit --json` | `{"status":"audited","assessment":{"domain":{"status":"witnessed"}}}` | Inspect proof dependencies, unused premises and the exact witness scope in [assessment](ContractAudit.md). |
| `playback --json` | `{"status":"played","model":"witnessed_mismatch","expected":0,"observed":1}` | Save `evidence` and `regression_cpp`. Only use `--native` on a trusted defined case. See [playback](Playback.md). |

For [mutable slices](Terminal.md#verify-an-in-place-transformation), use
`--infer-transform` or `--transform NAME` with `spec`, `start` or `generate`.
Source selection supports a single mutable `while` or `for` loop. The
reported `slots` include an integer cursor declared in the initializer.
A mutable loop containing `break` or `continue` yields an unsupported
layout in the [catalog](#find-a-starting-point-in-a-c-file).

Both modes accept `--examples FILE`. Supply 1 to 32 rows, each with two
equal-length arrays of up to 16 signed 32-bit integers. Include the entire
buffer even when only a prefix is live. The following rows illustrate
the three signatures. Use one signature per file.

```json
{"xs":[2,0,1],"after":[0,1,2],"expected":null}
```

```json
{"xs":[0,1,2],"key":1,"after":[0,2,1],"expected":1}
```

```json
{"xs":[1,3,4],"key":2,"after":[2,3,4],"expected":null}
```

Use an explicit null for any void return. Include a signed 32-bit
`key` for calls with an extra scalar, including void updates. A returned
boundary requires a key and lies between zero and the buffer length.
Each row must describe an admitted input.
`spec` returns `decision` of `explicit`, `unique` or `ambiguous`.
When ambiguous, choose the entry in `question.inputs` by presence of
`key` and the `returnsBoundary` flag. Copy its `xs` and optional `key`
into the example and supply `after` and `expected`. Scalar void updates
use `[1,3,4]` with key 2. Plain void calls use `[0,2,1]`. Calls returning
a boundary use `[1,0,2,1]` and key 1. The legacy `question.xs` defaults to the four-cell array
until a single signature remains. Each `question.answers[].example` is a complete valid
row for the named candidate. Partition answers illustrate one permitted
ordering. For `inconsistent`, inspect the first failing `index` and
`predictions[].reason` for the remaining candidates. Reasons cover
`signature`, `outside_domain`, `contents`, `boundary`, `stable_prefix`,
`unchanged_suffix`, `multiplicity`, `partition_side` and `outside_frame`.
For scalar void updates the last reason identifies a changed protected
cell. Both it and `contents` include the zero-based cell `index`,
`expected` and `observed` in the prediction. Ambiguous requests
to write a target return `ambiguous_contract` before project selection.

For a chosen transform, `spec` and the static catalog include
`effectExample`. This example uniquely selects the operation and rules
out returning the original buffer with the specified return value. With
at least one submitted example, `spec` and the preview or generated
`contract` include `unchangedAllowed`. True means every submitted input
can retain its initial contents under that contract with its stated
return. For a partition this can hold even when the supplied example
reordered some cells. Review the extra example independently. Theseus
does not insert it into the specification.

For `mark-rise`, `mark-fall`, `mark-change` and `mark-equal`,
`countContract` names the corresponding read-only count of adjacent
pairs. With examples, `missingComparisons` lists the unobserved members
of `["rise","tie","fall"]` in that order. A unique choice may still miss
a tie. Review `effectExample` for an input covering all three. Empty
arrays and singletons contribute no pairs. Read these fields on the
chosen `spec` result or the preview or generated `contract`.
`Audit.countOnes` connects the mathematical output to the count
objective. `Audit.comparisons` checks the reported gaps when examples
are supplied. The coverage theorem concerns only flags
determined by the order of neighbors.

To narrow the interview in an existing project, use
`theseus spec --infer-transform --function clamp_min --json`. With
`--function`, either transform selector accepts `--compile-commands`,
`--tu` and `--entry`. This reads the selected compilation database entry
and translates the function to discover the layout. It creates no target
or configuration. `source` includes the signature, location, build entry,
parameters, result, roles and slots. The candidates depend on the signature
and your examples. The tool does not use the function's output as evidence
of intent. Unsupported signatures or layouts return `unsupported`.

For a unique or explicit choice, append the returned `previewArguments`
as separate arguments to `theseus start --target NAME` in the same working
directory. Add `--json` for structured output. This selects the same build
entry and signature with `--preview`. Review the fresh translation and
examples again if inputs changed. An ambiguous response offers one
`question.inputs` entry and omits `previewArguments`.

Both `preview` and `generated` report
`contract.family = "transform"`, `profile = "library"`, `name`, `roles`,
`parameters`, `slots`, `domain`, `examples` and a human-readable `objective` in the
`contract` object. Check `returnsBoundary`, `modifies` and the exact
predicate in the preview's `spec`. When present, `keyRole` is `limit`,
`value` or `comparison`.
Use one selector. Combining a transformation with a query selector,
`--from-query` or `--apply` returns `invalid_input`. Unsupported
signatures and loop layouts return `unsupported` before registration.
For `rectify`, `suggestedExamples` includes a negative reading because the
interview input only contains colors. For `zero-key` a second example
exercises matching values. A differing author file
returns `conflict`. Require `verified` from
`verify --expect-lock DIGEST` and check `boundary.profile = "library"`.
These statements do not support `trust`, `check-change` or query archives.

### Mutable counterexamples

Run `refute-transform` against any of the 34 generated, locked mutable
contracts. Use the original or changed body with the same build settings,
tool installation, argument roles and private slot count. Custom statements
and proof tasks are unsupported.
The command checks the locked import, reconstructs the statement including
its examples and translates the live source. It ignores the working proof.

- `--from-examples` runs the complete inputs stored in the locked spec,
  in source order. Each row supplies its own array and optional key.
  The working JSON file is ignored. A different legal partition order
  is accepted. The response includes `search: "examples"`, the number of
  rows in `pairs` and, for a confirmed witness, the zero-based row number
  in `origin.sample`. This mode requires at least one reviewed example
  and cannot be combined with `--values` or `--max-length`.
- `--from-boundaries` tests the ordered `boundaryExamples` listed by
  `catalog` and `spec --transform NAME`. It works without locked examples.
  Arrays and keys come from the reviewed contract type. The expected
  output is checked against the full relation, including all legal partition
  orderings. The response includes `search: "boundaries"`, the number
  of inputs in `pairs` and, for a confirmed witness, the zero-based row
  in `origin.boundary`. Use this mode separately from `--from-examples`,
  `--values` and `--max-length`.
- In the default `bounded` search, `--values` supplies 1 to 16 distinct
  signed 32-bit integers. Defaults are `[-1,0,1]` for `rectify` and
  `[0,1,2]` otherwise. They supply cells and, where present, keys. The search checks
  lengths zero through `--max-length` (default 4, maximum 8) up to 10,000
  inputs. The `pairs` count includes each array once without a key
  and once per scalar value with a key. `sort-012`
  skips arrays with any other values and reports their count in `excluded`.
- All three modes inspect a single returned buffer per input.
  Each proposed observation must fit within `--fuel` including the call
  (default 512, range 1 to 1024). A count needs another `5 * length + 3`
  steps after the call. No normal observation, no mismatch or a failed proof yields
  `inconclusive` (exit 2). Inspect `reason` and any `failure`.
- `counterexample` (exit 0) requires a new library lock and independent
  `leanchecker` replay. The bundle's `Claim` includes the negation of
  `Requested`, the expected observation and the execution witness.
  Each `witness` includes the input `xs` and the observed integer
  `observed`. A void call always reports a cell. For scalar void updates
  the witness includes `key` and the report adds `region`. The value
  `preserved` means the cell should retain its original value. The value
  `updated` means the cell is inside the update region.

  | `kind` | What was observed | `expected` |
  | --- | --- | --- |
  | `boundary` | Integer return | Required boundary |
  | `cell` | Cell at zero-based `index` | List of all permitted values |
  | `multiplicity` | Occurrences of input `value` in a partition after one call | Occurrences in the input |

- Save `regression_cpp` to test that observation in the caller's own
  test harness. `roles` preserves argument order. `operatorChanges` lists
  matched source edits and may be empty. These fields are diagnostic aids.
- `lock` identifies the reviewed requirement. Optional `--out NEW_DIRECTORY`
  publishes the checked refutation only on success. Replay with
  `verify --target NAME --bundle NEW_DIRECTORY --expect-lock REFUTATION_DIGEST`
  using `refutationLock` and the same changed source. The result verifies
  the negative claim in that bundle. The author files retain the positive claim.

### Read-only queries

For read-only queries, `spec` accepts zero or one `--examples FILE`. The automatic interview
returns `decision: unique` or `ambiguous`. For ambiguity, `question.answers` maps
each possible `expected` to its remaining `contracts`. The largest group
has `question.maxRemaining` entries. The suggestions do not inspect C++.
Both `start` and `generate` accept the same file. With multiple matches,
they report `ambiguous_contract` unless a matching `--contract` was supplied.
`inconsistent` identifies the first zero-based `index` eliminating the
remaining candidates and their `predictions`. Both errors exit 1.

[`--infer-slice`](QueryContracts.md#infer-a-slice-query) is available on
`spec`, `start` and `generate`. It considers 46 keyless contracts using
rows with `xs` and `expected`. An ambiguous response supplies both
`question` for an adaptive interview and `batchInputs` for offline labels.
`spec` returns `suggestions` with exit 0. For the same ambiguous input
the other two commands exit 1 with `ambiguous_contract`. A unique result
lets generation proceed. Use only one selector per command. The default
interview without this flag still covers eight keyed contracts.

[`--infer-subarray`](QueryContracts.md#find-the-best-contiguous-sum)
on the same three commands restricts the interview to `subarray-min`,
`subarray-max` and their `-nonempty` variants. The two `batchInputs` are
`[-3,-1]` and `[1]`. An overflow in the running suffix sum excludes the
input. In `spec`, `exclusions` records the zero-based sample and the
first overflowing addition. An empty input excluded by the nonempty
policy has no overflow entry. Its proof includes `Audit.emptyExcluded`.

Read `sumIntervals` in the suggestion or generated contract. Each entry
identifies a zero-based `sample`, an `Audit.sumIntervalN` lemma, `start`,
`endExclusive`, `values`, `sum` and a `role` of `optimum` or `overflow`.
A nonempty policy on an empty array has no interval. When a raw sum
overflows, the interval ends at the first unsafe addition. Predictions
on a conflict, a refutation and its replay provide `sumInterval` without
a sample or lemma. An explanation is checked when its generated proof
passes. The refutation itself certifies the expected and observed values.

[`--infer-keyed`](QueryContracts.md#infer-the-role-of-an-integer-parameter)
on `spec`, `start` and `generate` covers the eight default contracts,
four signed folds, six transition counts, four record counts, two
running balance extrema, two ordered differences, two full window sums
and four window start policies, six first matching windows, two absolute
distance sums and six first crossings of a running sum.
Supply `key` in every row.
The three `batchInputs` are objects with `xs` and `key`. On a unique
choice, read `keyRole` in the suggestion or `contract.keyRole` in the
generation result. It is `comparison` for a fixed comparator, `seed` for
an initial accumulator, `previous` for the preceding reading, `record`
for an earlier high or low, and `width` for a window size.
The `roles` array still identifies the parameter as `key`.

[`--infer-crossing`](QueryContracts.md#stop-at-the-first-threshold-crossing)
offers `prefix-ge`, `prefix-gt`, `prefix-le`, `prefix-lt`, `prefix-eq` and
`prefix-ne` with `keyRole` of `comparison`. The two `batchInputs` are `[-1,1]` and `[1,-1]`,
each with key zero. The answer is a zero-based inclusive endpoint or
−1 on a miss. Use `null` if an addition overflows before or at the
first match. Later additions cannot cause an exclusion.

[`--infer-distance`](QueryContracts.md#measure-motion-or-deviation-from-a-target)
selects `sum-abs-deviation` (`keyRole` of `comparison`) or `total-variation`
(`previous`). A subtraction in `exclusions` uses the larger value as
`accumulator` and the smaller as `operand`. An addition uses the running
sum and the next absolute difference. Both contracts return 0 for an
empty slice with an in-range reference.

[`--infer-window-first`](QueryContracts.md#find-the-first-matching-window)
uses width 1 on `[-1,0]` and `[1,0]` to separate `window-first-ge`,
`window-first-gt`, `window-first-le`, `window-first-lt`, `window-first-eq`
and `window-first-ne`. The `keyRole` is `width`. Compare each full sum
with zero and return the earliest zero-based start, or −1 on a miss.
A match has role `hit` in `windows`. Exclude nonpositive widths and
any overflow while filling, subtracting or adding through the first
hit. The remaining elements must fit signed integers even when unread.

[`--infer-window`](QueryContracts.md#find-the-best-fixed-width-sum)
separates six operations in one question. The sums are `window-min`
and `window-max`. The zero-based positions are `window-argmin-first`,
`window-argmin-last`, `window-argmax-first` and `window-argmax-last`.
A safe short input gives 0 for sums and −1 for positions. Each entry in
`windows` has `sample`, `lemma`, `start`, `endExclusive`, `values`, `sum`
and `role`. Role `optimum` identifies the returned start for a position
query and the earliest winner for a sum query. The first interval
that fails a signed check has role `overflow`. For a subtraction at
index `i`, it ends just before `i`. For an addition, it includes `i`.
The `exclusions` array records the operator and operands. An invalid
width or a safe short input has no interval. A conflict, refutation or
replay gives a single `window` without the sample and lemma fields when
such an interval exists.

[`--infer-excursion`](QueryContracts.md#find-the-largest-rise-or-drop)
on the same three commands asks one question about `max-rise`, `max-drop`,
`balance-min` and `balance-max`. The first two use `keyRole: previous`.
Read `orderedPairs` on the suggestion or generated contract. Each entry
includes a `sample`, a `lemma`, the two readings `earlier` and `later`,
a `difference` and a `role` of `optimum` or `overflow`. Both `start` and
`endInclusive` index the sequence beginning with the opening key at 0.
The first excluded difference uses `operator` set to `-` with the left
operand in `accumulator` and the right operand in `operand`. Its
`index` in `xs` is one less than `endInclusive`. A prediction or refutation
includes one `orderedPair` without a sample or lemma.

Use `spec --contract NAME` to check an explicit named objective.
[`seeded-min` and `seeded-max`](QueryContracts.md#reduce-signed-values-with-a-seed)
return signed results. `key` denotes the seed in examples and argument
roles. The suggested inputs include empty lists with nonzero seeds.
Generate them with the explicit name or with `--infer-keyed` and
examples that identify one contract.

[`spec --infer-extremum`](QueryContracts.md#choose-a-value-or-a-position)
selects one of two unseeded values and four indices with a single
answer on `[-2,4,-2,4]`. `min-value` and `max-value` are signed and
require nonempty input. Use `expected: null` for the empty slice.
Their generated proofs include `Audit.emptyExcluded`, `Audit.extremal`
and `Audit.atIndex`. No key or seed is required.

[`spec --infer-arg-extremum`](QueryContracts.md#locate-a-minimum-or-maximum)
selects the first or last occurrence of a minimum or maximum. The question
omits `key`. The answer to `[0,1,0,1]` identifies exactly one index contract.
All four return zero on empty input. On nonempty input, the generated
`Audit.extremal` proves the bound, optimality and tie rule.

[`spec --infer-neighbors`](QueryContracts.md#infer-a-query-about-neighbors)
combines position, flag, count and longest-run queries. It considers
36 contracts and asks at most four questions of length zero or three.
On the first triple, `question.answers` can include 2 for a count and
3 for a search that missed or a run spanning the slice. A later mixed
triple can distinguish two contracts that agree on all uniform triples.
Use `arguments` only when `decision` is `unique`.

[`spec --infer-order`](QueryContracts.md#check-ordering-across-the-whole-slice)
uses binary results for twelve predicates over adjacent elements.
It asks at most four questions starting from the empty slice. Both this
interview and the endpoint interview below accept examples without a
`key`. A stored logical key does not add a parameter to a two-argument
call. Check `contract.roles` for the actual declaration order.

An explicit or unique [transitive order check or prefix](QueryContracts.md#explain-the-first-violation)
includes `firstViolations` in the spec response and under `contract`
on generation. Each row names a supplied `sample`, the right endpoint
`index`, the two signed values `previous` and `current`, and a generated
`lemma`. Indices start at zero. A sample that passes the whole check
has no row. These are predictions until the proof checks.

On `inconsistent`, a prediction can carry `firstViolation` with
`index`, `previous` and `current`. On a refutation or replay, the
same field can appear beside `witness`. It explains the reviewed order
predicate on that input, and is absent if the input satisfies the order.
It is derived from the input and carries no sample or lemma identifier.

[`spec --infer-adjacent`](QueryContracts.md#find-the-first-matching-pair)
selects among twelve searches over neighboring elements. Examples use
`xs` and `expected`. Answer `question.xs` from the requirement.
Each `question.answers` row lists the contracts with that result.
`question.maxRemaining` bounds the surviving count. Following the
suggested questions selects a unique contract in at most two answers.
Pass its `arguments` to `start --preview` and review both the comparison
and the endpoint. Pointer and length may appear in either order.

[`spec --infer-pair-count`](QueryContracts.md#count-pairs-within-a-slice)
compares only neighbors within the input. The six contracts return
zero on empty and singleton input. The question omits `key` and
separates every pair of contracts in one call.

[`spec --infer-pair-run`](QueryContracts.md#find-the-longest-ordered-interval)
measures the longest contiguous interval in elements. The question
omits `key`. Six answers from 2 through 7 each select one contract.
All six return 0 on empty input and 1 on a singleton. The generated
`Audit.contiguous` theorem describes the result using `List.IsInfix`.
The unique suggestion and the generated contract contain
`longestIntervals` with one row per sample. Each row names a lemma
checking the leftmost maximum and records `sample`, `start`,
`endExclusive` and `values`. An empty input yields the empty interval
at zero. Inconsistent predictions and refutations use the singular
`longestInterval` without a sample number or lemma.

[`spec --infer-balance`](QueryContracts.md#track-the-lowest-or-highest-balance)
separates the four signed folds and two balance extrema on `[5,-4]`
with key −2. `balance-min` and `balance-max` share the entire domain
of `seeded-sum`, including intermediate overflow exclusions. The
proof includes `Audit.attained` and `Audit.optimal` for the balance
over every prefix, including the empty one.

[`spec --infer-records`](QueryContracts.md#count-new-records) uses the
initial record as `key`. The response to `[0,0,1]` with key 0 identifies
one of four strict or inclusive high and low counters. A unique result
has `keyRole: record` and `arguments` for generation. The proof includes
`Audit.recordAt` and `Audit.recordBatches`.

[`spec --infer-transition`](QueryContracts.md#count-transitions-between-readings)
uses `key` as the immediate predecessor of the first element. The
six count contracts have distinct answers on the supplied question.
The `question.answers` rows contain `expected` and `contracts`.
For a unique result, review `objective` and `domain`, then use
`arguments` with `start`. The default interview stays separate.

[`spec --infer-count '[0]'`](QueryContracts.md#infer-a-count-filter-from-requirements)
uses a separate family of single comparisons and pairs joined by AND.
`considered` counts initial candidates, `filters` lists surviving JSON
strings, and `question.answers[].remaining` counts each answer's group.
For a unique result, review `countWhere` before passing `arguments` to
`start`. No import or theorem is produced by inference.

[`spec --infer-where '[0]'`](QueryContracts.md#infer-a-filtered-operation-from-examples)
uses `scans` to compare all twelve filtered operations. A unique result
provides `domain`, `objective`, `arguments`, `suggestedExamples` and
`coverage`. For a sum, it also provides `exclusions`. For an ambiguous
result, use `question.xs`, `question.key` and the groups in
`question.answers`. A group's `expected` can be a negative integer or
`null` for an excluded call. The CLI withholds `arguments` until a
single candidate remains. A nested `int32Aliases.arguments` is a
separate proposal for review.

[`spec --infer-scan '[0]'`](QueryContracts.md#infer-both-the-operation-and-the-filter)
uses the same literals and grammar across counts, first hits, trailing
misses, last endpoints and longest matching runs. Each entry in `scans` carries a `name` and
a JSON string `filter`. A unique result provides `arguments` for review.
For ambiguity, inspect `question` and each answer's `remaining`.
For `inconsistent`, inspect the failing `index` and `possibleResults`.

[`spec --infer-run '[0]'`](QueryContracts.md#ask-which-run-to-measure)
asks for the length of a matching prefix, suffix or longest run, or
a count. Look for `--prefix-where`, `--suffix-where`,
`--longest-run-where` or `--count-where` in the unique `arguments`.
A five-element question can distinguish all four for one predicate.

[`spec --infer-flag '[5]'`](QueryContracts.md#check-whether-any-or-all-readings-match)
uses the same `scans` format for `--any-where` and `--all-where`. These
contracts return 0 or 1. On an empty list the respective answers are
0 and 1. An empty `question.xs` is a valid probe. Pass a unique result's
`arguments` to `start` after review.

[`spec --infer-search '[0]'`](QueryContracts.md#choose-the-result-on-a-miss)
uses `scans` for first matches with a length fallback (`--find-where`)
or a −1 fallback (`--index-where`). Results and question groups can
contain −1. Empty input is admitted by both. A `null` answer excludes
an input and conflicts with either contract.

[`spec --infer-index '[0]'`](QueryContracts.md#distinguish-the-first-and-last-valid-readings)
chooses between `--index-where` and `--last-index-where`. Both return
−1 on a miss. A question may repeat a matching element to separate the
two conventions. Each entry in `scans` carries the operation and filter.

Filter interviews can return `int32Aliases` on an ambiguous result
with no separating question. It contains a proposed `name`, `filter` and
`arguments`, plus a count of other spellings in `alternatives`.
Agreement covers signed 32-bit elements and keys only.

For generated drafts, `diff-query` classifies `returnComparison` as
`different`, `same_on_shared_int32` or `unresolved`. Domain changes
remain separate. A `domain` of `incomparable` reports one input lost
in `domainWitness` and one gained in `reverseDomainWitness`. Such an
input can exceed signed C++ limits. See [coverage](QueryContracts.md#catch-a-change-in-the-requirement-before-proving-it).

With [`--count-where`](QueryContracts.md#count-elements-matching-a-predicate),
`spec` checks an explicit conjunction and returns `decision: explicit`
and the Lean `objective`. Pass the same comparisons to `start` or
`generate` in place of `--contract`. An explicit predicate can be
combined with `--examples` and checked after a change. Use
[`coverage` and `suggestedExamples`](QueryContracts.md#review-the-boundaries-before-importing-c)
to inspect equality and single-comparison failures before import.
[Unsorted searches](QueryContracts.md#search-unsorted-data) accept
`--find-where`, `--index-where`, `--last-index-where`, `--prefix-where`,
`--suffix-where`, `--since-last-where`, `--last-end-where` or
[`--longest-run-where`](QueryContracts.md#prove-the-longest-stretch-of-valid-readings) with the same
grammar and response fields. Their suggested examples include an empty
list and, when available, mixed pairs and repeated hits. The
`coverage` indices refer to predicate satisfaction, even when a
matching singleton has result zero.

[Repairability](Repairability.md) adds three queries after `generate`.
All accept `--target`, repeated `--editable`, `--request FILE`, `--out NEW_DIRECTORY`
and the search budgets `--arity`, `--depth`, `--nodes`.

| Command | Status and decision fields |
|---|---|
| `repairability` | `impossible` with a replayed obstruction, or `verified_repair` with a checked replacement or `unchanged:true`. |
| `localize` | `analyzed` with numbered `reports`, the selection `universe` and a `mandatory` summary. A positive subreport with `requiredKeys` includes a necessity theorem in its own contract. |
| `requirements` | `minimum_information` with the exact fixed-width `bits`, example `encoder` and `decoder`, and lower-bound `witnesses`. |

An inconclusive search can return `unknown` with exit code zero and no theorem.
Failed verification is an error. Check the individual lock, semantic profile and
empty-kernel replay. The summary and previews are untrusted. Use
`trust --bundle DIRECTORY --expect-lock DIGEST` on the chosen contract.

`--target NAME` selects a saved target. Names begin with a letter and continue
with letters, digits, underscores or hyphens. Without it, commands use the
last selected target, initially `default`. `init` changes the common build
selection. Use `init --target NAME --tu FILE` to pin and activate a target
with its own build entry. Subsequent changes to the default leave that
target's selection intact. See the
[flag profile](CompilationDatabase.md) and [provenance fields](Selection.md).

For parallel jobs, pass `--target NAME` on **every** command. A named
target with a pinned build entry and a selected declaration can keep
its snapshot across a sibling's registration or an active-name change.
An open `session --target NAME` can keep its branches too. Changes to the
selected declaration, its build pin, shared settings, source evidence,
target files or SDK still participate in freshness checks. A target
using the shared build entry, or a command relying on the active name,
continues to track the whole project file. Reloading an implicit session
retains that behavior. Use separate names for concurrent writers.

## Invariant diagnostics

Import `Theseus.Interface.Induction` and use named definitions for the
problem, candidate and sample list. The [counting example](Terminal.md#diagnose-a-loop-invariant)
puts this command in `Proof.lean` before the theorem under construction.

```lean
cpp_check_invariant exitOnlyFails for scan with exitOnly on probes
```

`Problem X S` gives Boolean `allowed`, `guard` and `post` predicates, a
start state and one deterministic iteration. A candidate has type
`X → S → Bool`. Samples have type `List (X × S)`. Both types must support
`Inhabited` and `Lean.ToJson`. The caller supplies this model and proves
how its laws apply to the selected source.

Read `proposals` from `goals --json` or session `{"op":"state","compact":false}`.
Select `kind = "invariant"` by problem and candidate. A reply can contain
earlier candidates as well. The second draft contains this proposal.

```json
{"kind":"invariant","problem":"scan","candidate":"exitOnly","status":"refuted",
 "phase":"step","samples":10,"sample":3,"theorem":"App.exitOnlyFails",
 "input":{"data":[7,4,7],"key":7,"expected":2},
 "constraint":{"ifIncluded":{"i":2,"count":0},"mustInclude":{"i":3,"count":1},
               "exclude":{"i":2,"count":0},"exclusionTheorem":"App.exitOnlyFails.exclude"}}
```

`refuted` names a Lean proof of `¬ Valid scan exitOnly`. The zero-based
`sample` identifies the first failed check. On allowed inputs the repair
must satisfy the following conditions.

* `entry` requires `include` at initialization.
* `step` requires `mustInclude` whenever the repair admits `ifIncluded`.
  If the successor immediately exits with a wrong result, `exclusionTheorem`
  proves every valid repair must reject the predecessor in `exclude`.
* `exit` requires rejecting `exclude` because it violates the postcondition.

`not_refuted` reports only that no supplied pair failed. It produces no
theorem. Always check the outer status, diagnostics and current goal.
The proposal is feedback. Use the generated Lean declarations and the
ordinary final replay for evidence.

### When a goal is already contradicted

The inspector also searches up to 32 in-scope theorems tagged
`@[theseus_refutation]` for a proof of the negation of the live target.
It instantiates parameters without changing the goal. `Q → ¬ P` with an
unfilled premise does not count as a refutation of `P`. At most eight
names appear in `goals[].refutations`. This is type lookup. A user lemma
can still depend on assumptions. Check its dependencies in final replay.

`cpp_check_invariant` registers its negative theorem automatically.
`suggest` returns matching `counterexamples` for a contradicted goal and
skips automatic tactic trials. The agent can still request explicit
trials. For an open `Valid` goal without a refutation, session `suggest`
tries `constructor` and reports the actual entry, step and exit premises.

### Can any invariant use only these observations?

Import `Theseus.Interface.View`. Give `cpp_check_view` a function from an
input and a loop head to the values available to the invariant. The result
can rule out *every predicate* on those values while the proof is open.
For example, in the count project with the same `probes` as before, try

```lean
def progressOnly (_ : Input) (s : Head) := s.i
cpp_check_view missing for scan observing progressOnly on probes
example (j) (ok : Valid scan j) : ¬ Visible progressOnly j := missing j ok
```

The input, state and observation types need `DecidableEq`, `Hashable` and
`Lean.ToJson`. The input and state also need `Inhabited`. Look for
`kind = "view"` in `proposals`. Indices in `path` are zero-based sample
rows from entry through the bad exit. A transfer changes the input or head
while preserving the observed values. A valid predicate restricted to
those values must give the same answer on both sides.

* `insufficient_view` names the impossibility theorem. Each valid repair
  must distinguish at least one pair in `separateOneOf`. With just one
  pair, `pairTheorem` proves the left head must be accepted and the right
  head rejected. With several, use `missing.separate` for the disjunction.
* `model_conflict` has no transfers. A path from entry to a bad exit
  refutes `Valid` for **every** predicate in this induction problem.
  Review the model and specification before drawing conclusions about C++.
* `not_refuted` carries no certificate. Try other inputs or prove the laws.

Search prioritizes paths with fewer transfers. The kernel rechecks the
reported obstruction. Its proof does not require optimality of the search,
completeness of the sample or a proof of the program.

To start with ordinary inputs use `crossRuns scan inputs 4`. It runs each
allowed input through at most four iterations, takes the resulting locals
at every cut, then runs up to four further iterations with those locals
on each allowed input. This can expose a bad exit from an impossible
combination of input and locals. A real execution may never reach that
combination. Use small, varied seeds. The number of continuations grows
quadratically in the number of inputs.

### Learn an invariant from measurements

Import `Theseus.Interface.Learn`. Inputs and heads need `Inhabited` and
`Lean.ToJson`. Provide named natural-valued measurements
and any facts that must be preserved by construction. In the count example
the agent knows the two counters and the objective on a whole array. The
`segments` combinator re-evaluates that objective on each prefix and suffix
defined by a counter. It needs no candidate formula.

```lean
def counters : List (Measure Input Head) :=
  [⟨"count", fun _ w => w.count⟩, ⟨"i", fun _ w => w.i⟩]
def measures := counters ++
  segments "matches" Input.data (fun q xs => objective xs q.key) counters
cpp_learn_invariant learned for scan requiring bounds from measures on probes limit 2000
```

Use `proposals[]` with `kind = "invariant_search"`. A `candidate` defines
`learned` and proves `learned.safe` (it implies `bounds`). The generated
definition is a conjunction of the required predicate and `=` or `≤` tests
between measurements. `atoms` indexes the measurements starting at zero.
`conjuncts` renders the author-supplied labels. Use `rewrite.name` and
`rewrite.type` for the actual Lean theorem. For example, `simp only
[learned.spec] at prior ⊢` unfolds a preservation premise and conclusion
to the comparisons without exposing any measurement indices. Session
`suggest` includes a matching rule under `rewrites`. Use the Lean
definition directly and supply a universal proof of `Valid scan learned`
to `viaInvariant`.

The optional `lowerBound` theorem rules out **every strictly shorter list
of tests in this language** for the original universal obligation, using
just the `teachingRows`. This is independent of whether the returned formula
generalizes. The command skips this certificate above 128 competing lists.

The learner starts with the required predicate. `refinements` records
each rejected proposal, the first failing row, the input, the head,
the obligation it violated and the successor on a step. `tabulated`
counts rows in the last comparison table. Each
failure adds one row and rebuilds the table so previously indistinguishable
comparisons can diverge. The sixth failure triggers a full table. Every
returned proposal is rechecked against the entire sample.

`limit` caps search states explored per language across all rounds,
including repeated visits to the empty conjunction. It does not cap measurement,
pruning or kernel work. `budget` means the frontier was cut. `no_samples`
means no admissible input. Neither emits a certificate.

`entry_conflict` means strengthening the required predicate cannot restore
entry. `no_candidate` names a proof that **no conjunction of any length**
in this language can satisfy the universal laws. Read `lessons` in order.
Each required state eliminates the tests it violates. At the last row
even the conjunction of every remaining test admits a contradiction.
To check arbitrary predicates on the same information use `cpp_check_view`.

Optionally append `with_sums` after the limit. Only a checked
`no_candidate` triggers a second round with sums of distinct measurements
added to the original vocabulary. Look at `grammar` as well as `candidate`.
The count example has two reports for `residual`. The first proves
`residual.impossible` over comparisons of count, total and unread matches.
The second finds `total = count + unread`. If the enlarged language also
fails, look for `residual.sumsImpossible`.

### How many measurements must a repair inspect?

Import `Theseus.Interface.Queries`. Choose the free observation `info`
and a list of paid measurements `flags`. A `Queries.Plan` either returns
a Boolean or asks for one measurement by index, then chooses the next
plan using the returned value. Out-of-range indices return zero.

```lean
cpp_query_bound cost for six observing info from flags at reference after 3 on swaps fuel 3 limit 256
```

Run `reference` for at most three steps. Keep the resulting locals and
replace the input by each element of `swaps` in turn. Retain the allowed
inputs with the same free observation that reach a bad exit in up to
three further steps. Look for `kind = "query_bound"` in `proposals`.

* `lower_bound` gives two theorems. `cost.hits` requires any valid plan
  to query at least one index in **each** set in `mustHit` on this
  particular run. The sets list the fields differing from each alternative.
  `cost` turns these requirements into a lower bound of `minimumReads`
  queries, even for adaptive plans. `exampleCover` meets the finite set
  constraints. Establishing a valid strategy still requires a proof.
* `insufficient_queries` names a proof ruling out every plan using the
  given measurements. At least one alternative agrees on all of them.
* `outside_domain`, `not_refuted` and `budget` give no theorem. `limit`
  bounds nodes allocated in the finite hitting set search. The search
  can be exponential. Keep examples small.

The unit of cost is a call to a measurement while evaluating the
invariant. A measurement can itself do arbitrary work. The bound gives
no estimate of program runtime, kernel time or agent effort.

## Files and acceptance

* Keep C++ sources, build inputs, author-owned `verification/NAME/Spec.lean`,
  `Proof.lean`, any helper modules, `tasks.json` and task answers under version
  control. Keep the reviewed `contract.lock.json` and prior versions in
  `history/` with the handoff. Include any witness input such as `playback.json`.
* `Imported.lean` and `source.json` are a machine-owned pair. Preserve both
  with a reproducible snapshot or regenerate both from the same pinned build.
  `generate` writes missing drafts only. Review `diff` and `provenance` on
  stale imports. `--apply` replaces a known generated pair and refuses an
  edited module. `Tasks.lean` is the generated link for task projects.
* `.theseus/project.json` records local absolute paths and selection. Keep
  caches, cancellation files and `.tasks` receipts local. On a different
  machine, configure and select again. Compare and approve any new identity.
  A new SDK path, changed spec or new task manifest requires `lock --revision`.
  Keep the previous lock to compare the two contracts. Verification after
  a revision establishes the revised claim only.
* A plain project compiles `Imported`, `Spec`, alphabetically ordered simple
  helper modules and `Proof`. Specify imports in Lean. Use `Spec` for the
  statement and its definitions. Keep proof-only laws in earlier helpers
  or in `Proof`. `TerminalAudit` and the optional checker names are reserved.
  Build in the supported deterministic fragment with self-contained modules.
  Declare all inputs. Direct uses of `include_str`, `include_bytes`, `IO.FS.`
  and `IO.getEnv` disable object reuse for that file. This text check cannot
  track arbitrary I/O by macros. Keep such inputs out of live sessions and
  incremental checks. Code, toolchain installation, filesystem and build are trusted.
* `lock` refuses an untouched draft. Define `App.Claim` in `Spec` as a predicate
  that uses its program parameter. The checker follows local definitions for a
  reference to `App.symbol` or, for the selected `main`, `Theseus.Logic.VerifiedMain`.
  These are structural checks. They cannot rule out a tautology or an unused
  condition in an arbitrary formula. Review the proposition and its witnesses.
  The lock records the selected Clang declaration,
  source, build, tools, approved assumptions, full
  spec, compiled Spec object digest, printed claim and optional task manifest.
  Semantic locks bind the translator and checker binaries, checker script
  and referenced model. Library locks bind the whole installation. A final
  check reports the full per-run tool and library digest as `installation`.
  A reader reviews any extra premises, hidden choices, cost and exit guarantees.
  There is no automatic check that an arbitrary proposition captures prose.
  `--update-source` accepts only build or translation drift. `--revision`
  explicitly accepts a changed target after comparison. The lock is a local
  agreement. Record the approved digest independently when evaluating work.
* `verify` and `replay` perform the same independent check from disk. They
  retranslate the current source, rebuild modules with warnings as errors,
  check the origins of `App.program`, `App.symbol`, `App.Claim` and `App.result`,
  require the literal theorem type and any task dependencies, inspect types,
  bodies and inductive constructors for unapproved assumptions and invoke
  `leanchecker` on all application units and the audit. Source and tool
  identity are rechecked. The allowed axioms are `propext`, `Classical.choice`
  and `Quot.sound`. For a semantic contract they also replay the complete
  proof dependency closure in an empty kernel. See [trust profiles](Trust.md)
  and [source correspondence](Selection.md).

## Session requests

Run `theseus session --target search --timeout 60`. Send one JSON object per
line. There is no greeting. Wait for the reply before the next request.
Requests can include `"schema":"theseus.project/v1"` and a Boolean `compact`.
Unknown request fields, unsupported schemas, empty IDs and ill-typed selectors
return `invalid_input`. Send a corrected request in the same session.
An error on launch ends the process. Commands targeting a proof use a
`cpp_inspect` line in `Proof.lean`. Existing `cpp_report` points populate
`obligations` too. Ordinary Lean edits are always possible on disk.

```jsonl
{"op":"state","compact":true}
{"op":"branches"}
{"op":"inspect","file":"search.cpp","line":7,"position":"before"}
{"op":"why","goal":"G"}
{"op":"suggest","goal":"G","laws":["correct"]}
{"op":"fork"}
{"op":"try","goal":"G","tactic":"assumption"}
{"op":"step","goal":"G","tactic":"intro c"}
{"op":"try","from":"CHILD","tactic":"intro key"}
{"op":"diff","from":"CHILD"}
{"op":"abandon","from":"CHILD"}
{"op":"ask","goal":"READ","question":"w.lo ≤ m ∧ m < w.hi"}
{"op":"try","goal":"G","tactic":"exact correct"}
{"op":"commit","from":"CLOSING"}
{"op":"profile"}
{"op":"replay"}
{"op":"reload"}
{"op":"close"}
```

These are examples across two proof states. Use [the worked proof](TerminalProof.md)
to get READ. A complete close exchange is `{"op":"close"}` followed by
`{"schema":"theseus.project/v1","status":"closed"}`. Piped input defaults to
full replies. Interactive terminals summarize routine operations. Set
`"compact":false` for the full trace, including local definitions and attempts.

* `state`, `goals` and `branches` show the selected snapshot. Omit `goal` only
  for a unique checkpoint. IDs are scoped to recorded inputs, module,
  checkpoint line and occurrence. `path` identifies a Lean obligation within
  a checkpoint. `parent` and `siblings` represent required work. Distinct
  tactics are alternatives. A `checkpoint` in an overall `checked` proof is
  historical. A `focused` point in a failing module may precede the actual
  error. Check the full diagnostics.
* `inspect` filters by C++ `file` (basename or full path), positive `line`,
  structural occurrence `path` (string) and `position` (`before`, `after` or
  `unspecified`). Use a full path if basenames collide. `contexts` keeps
  alternatives separate. A proof annotation
  `cpp_inspect -- @7 before` or `-- @4 after` produces `point.origin = author`.
  Other origins are `rule` and `unavailable`. Line associations are navigation
  aids. Only the typed context justifies a fact. An empty list means no
  recorded proof observation. `why` and `explain` return the goal with
  `locals`, `expanded` type, rule, span, `details` and available `resources`.
  Missing fields are unknown. No inferred concrete run is attached.
* `ask` takes a short Lean proposition using those bindings, arithmetic,
  comparisons, logic and list indexing. A checked local term or its negation
  gives `proved` or `refuted`, with `scope`, `reference`, `step` and `fork`.
  The new fact is available in that fork. A refutation here proves the
  negation in this context. `unknown` means neither direction succeeded,
  including some elaboration failures. The strategy tries `assumption`,
  `omega`, `decide` and `simp_all`. No unreachability claim follows.
* `try` and `step` apply one step to a private text version. Example result
  fields are `{"status":"checked","fork":"F","trial":{"committed":true,"proof":{"constants":["App.correct"],"requiredChildren":[]}}}`.
  `trial.committed` describes only the private attempt. `failed_attempt`
  carries `failure`, `trial` and the full `unchanged` state in detailed mode.
  `open` reports remaining children and siblings. A change that breaks the
  following proof may have a local success and a later `lean_error`.
* `fork` names an immutable state. Explicit `from` selects it, otherwise each
  operation starts at the disk root. Use IDs from that state. Up to 32 recent
  entries are kept. `abandon` forgets one. `diff` compares against the root,
  or the previous disk state without `from`. Equal printed contexts are
  suggestions only. `commit` re-elaborates a changed fork with ordinary Lean,
  checks freshness and atomically updates `Proof.lean`. It does no Git work.
  Partial progress may be saved. Only the disk version can be replayed.
* `profile` includes `workerVersion`, `barrier_ms`, prerequisite `profile`
  rows, rule attempts and measured `steps`. Prefix a tactic with `cpp_meter`
  for its module, line, text and raw heartbeat delta. Measured replay steps
  directly under a checkpoint include the occurrence, source point, rule and
  proof dependencies where available. A module's `reason` distinguishes
  `unchanged`, `fresh`, `cold`, `source`, `dependencies`, `tools`, `trial`,
  `external_input`, `unknown_dependencies`, `invalid_receipt` and `invalid_object`.
  Invalid cache entries trigger elaboration. Prior observations can
  be reused by Lean. Measure elapsed time and new runs separately.
  A cached module has zero elaboration time. Scanning and validation still
  cost time. Keep all timing and heartbeat observations separate from IDs.
* Save a new proof and request `state`. A persistent Lean worker waits for
  diagnostics with the right document and version. The next disk edit
  invalidates forks. For a changed prerequisite refresh generated files as
  necessary and `reload`. From another terminal use `theseus cancel --target search`
  to interrupt worker elaboration. Then send `reload` or restart. Use one
  session per target. `--timeout` is 1–240 seconds per bounded Lean process
  or worker request, default 240. It is not a total job deadline.
  `session --fresh` skips the prerequisite cache at startup. To avoid all
  incremental elaboration use `check --fresh` in a new process.

### Authoring and suggesting a local law

Import `Theseus.Framework.Inspect` in a project helper or state a theorem
above the current proof. For example, after `cpp_readonly_prove selected`
in the search quickstart, register a law inside `namespace App` with

```lean
@[theseus_law] theorem copyResult : Claim program := correct
```

Import the helper from `Proof.lean` if applicable. The checkpoint examines
up to 32 distinct registered names including the default candidate `App.correct`.
Lean compares theorem types and conclusions with the current target using
reducible transparency. Up to eight matches appear in `goals[].matches`
and `suggest`'s `typeMatches`. A match has no checked application yet.
Ask `{"op":"suggest","laws":["copyResult"]}` at the single open claim.
The session tries up to three supplied names via `apply`, then type matches
and candidate tactics, at most four trials in all. Read `accepted`, `premises`,
`error`, `steps` and `proof` for each.
Use `{"op":"try","tactic":"apply copyResult"}` to produce a selectable edit.

The small step language accepts `assumption`, `omega`, `rfl`, `decide`,
`constructor`, `simp`, `contradiction`, `skip`, `cpp_scalar_body`,
`cpp_scalar_run`, `cpp_scalar_step`, `cpp_vc_run`, `cpp_vc_auto`,
`cpp_vc_step`, `cpp_vc_store`, `cpp_scope_cleanup` and `cpp_scope_step`.
`exact`, `apply`, `intro`, `unfold`, `cpp_scalar_enter`, `cpp_range_enter`
and `cpp_vc_next` accept simple identifiers or natural numbers. Normal Lean
scope and imports still apply. No arbitrary scripts in protocol steps.
This isolation restores proof state. It cannot undo I/O by project code.

## Task commands and outcomes

For a manifest project use `theseus task graph`, `theseus task export Client --out DIR`,
`theseus task worker DIR`, `theseus task check Client --from DIR`,
`theseus task diff DIR` and `theseus task compose`. Use `--replace` on
the last command or after `--from DIR` only after reviewing drift. A local
answer uses `theseus task check Client`. A detached worker needs no parent
directory. Example projection for a checked implication is
`{"status":"conditional","nodes":{"Client":{"status":"conditional","open":["Provider","Representation","Store"]}}}`.
Read the actual node order and types. See [tasks](Tasks.md) for both complete
examples, resource rules, graph closure and revisions.

CLI exit 0 signals the requested operation succeeded. Only `verified` means
the full named target passed acceptance. `conditional` and `composed` are
task outcomes. `checked` is feedback or an isolated result. A verified
refutation from `counterexample` returns `counterexample` and exits 0.
The CI command `check-change` reports that result as `refuted` and exits 1.
Its optional [`--proof FILE`](QueryContracts.md#try-an-agent-proof-in-a-separate-file)
selects a separate positive proof for this run. Track it by `proofSource`
and `proofHash`. Read failed elaboration feedback under `proofAttempt`
(`script`, `diagnostics`, `goals`, `proposals`, `attempts`, `obligations`, `steps`).
Only the top-level `proof` belongs to the replayed statement.
For [multiple candidates](QueryContracts.md#compare-several-proof-candidates)
use `--proofs '["a.lean","b.lean"]'` on `check-change` or `check-query`.
Read `proofAttempts` for per-file feedback and timing. On `verified`,
`selectedProof` is a zero-based index into that array.
The [default `check-change` search](QueryContracts.md#check-a-change-in-ci)
reports `search: "auto"` and the `phases` reached after an unsuccessful
proof. It tries reviewed examples when available, comparison boundaries
and bounded lists, in that order. `counterexample` defaults to bounded
lists alone. Select a single strategy on either command with
`--from-examples`, [`--from-boundaries`](QueryContracts.md#probe-the-thresholds-in-the-reviewed-spec)
or explicit enumeration bounds.
Both `open` and `inconclusive` exit 2.
All other failures exit 1. Session subrequests use the JSON status directly.
See [diagnostics](TerminalTroubleshooting.md) for recovery.
