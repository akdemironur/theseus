# Verify a C++ function from the terminal

Start with an [installed Theseus SDK](#build-the-sdk-once) on x86-64 Linux,
Lean 4.37.1, Clang 22, CMake, Ninja, GNU coreutils and GNU diffutils. Add the
SDK's `bin` directory to `PATH`. Run the examples in Bash. Use trusted projects
because Lean metaprograms and project builds can perform I/O.

For an agent working in another repository, point it at the installed
[Theseus skill](../skills/theseus-verify/SKILL.md) and give it the
requirement, relevant build and any approved digests. The entire
`skills/theseus-verify` directory can travel with the project.
Installing the SDK leaves your agent configuration unchanged.

## How the CLI workflow fits together

Work at the root of a project that exports `compile_commands.json`.
For a new target, `theseus start --target NAME --tu FILE --function SIGNATURE`
combines the first three operations below. Add `--preview --json` to
inspect the selection and both proposed author files without writing them.
For a writable array, [select a transformation](#verify-an-in-place-transformation)
to specify both the result and the final contents.
For a read-only array query, an agent can start from the caller's
requirements before it reads the implementation. Pick the row matching
the parameters. The pointer and length can appear in either order.

| Inputs | Interview | What it can select |
| --- | --- | --- |
| Array and length | [`theseus spec --infer-slice --json`](QueryContracts.md#infer-a-slice-query) | 46 contracts for positions, values, runs, order checks, counts and [contiguous sums](QueryContracts.md#find-the-best-contiguous-sum) |
| Array, length and an integer | [`theseus spec --infer-keyed --json`](QueryContracts.md#infer-the-role-of-an-integer-parameter) | 46 contracts for [first matching windows](QueryContracts.md#find-the-first-matching-window), [first crossings](QueryContracts.md#stop-at-the-first-threshold-crossing), [motion and deviation](QueryContracts.md#measure-motion-or-deviation-from-a-target), [window sums and starts](QueryContracts.md#find-the-best-fixed-width-sum), comparisons, searches, folds, transitions, records, [ordered changes](QueryContracts.md#find-the-largest-rise-or-drop) and [balances](QueryContracts.md#track-the-lowest-or-highest-balance) |
| Array with a filter involving constants | [`theseus spec --infer-where '[0]' --json`](QueryContracts.md#infer-a-filtered-operation-from-examples) | A predicate and operation from the caller's thresholds |

Use `question` to answer one input at a time. For the first two rows,
`batchInputs` also lets an independent reference supply all the answers
in one pass. The default `theseus spec --json` still offers
[eight count and search contracts](QueryContracts.md#choose-from-examples).

| Command | What it does |
| --- | --- |
| `theseus catalog --json` | [List all named contracts](TerminalAPI.md#discover-named-contracts) with example inputs, proof profiles and the arguments for `spec` or `start`. |
| `theseus catalog --project --json` | [Rank candidate loops](TerminalAPI.md#rank-candidates-across-a-project) and prepare interviews across a compilation database. |
| `theseus init` | Initialize a Theseus verification workspace (`verification/`) in the project. |
| `theseus inspect --function … --target NAME` | Locate a C++ declaration (or template instantiation) via Clang 22 and record its build settings. |
| `theseus generate` | Emit `Imported.lean` (the C++ model), plus starter `Spec.lean` and `Proof.lean` files. |
| `theseus lock` | Hash and pin the reviewed C++ source and `Spec.lean` so later drift is detected. |
| `theseus check-change --expect-lock DIGEST` | Prove a reviewed query against a fresh translation or try to refute it. [Run in CTest](QueryContracts.md#run-from-ctest). |
| `theseus refute-transform --expect-lock DIGEST` | [Check a return, cell or element count](#refute-a-changed-transformation) against a locked in-place contract. |
| `theseus counterexample --expect-lock DIGEST` | [Find a failing call](QueryContracts.md#find-a-counterexample-after-a-source-edit) and replay the proof of disagreement. |
| `theseus session` | Open an interactive JSON-line session to test Lean tactics and probe concrete inputs. |
| `theseus verify` / `theseus replay` | Re-translate the C++, check the proof, and independently replay compiled modules in `leanchecker`. |

After `generate`, you can also [check whether editing a helper can fix the program](Repairability.md) using input and output examples. The original proof can remain open.

## First proof from two examples

Start in a fresh directory with the SDK on PATH. The requirement is to
count new highs, excluding ties. Given an initial high of zero, both
`[0,0,1]` and `[4,1,2,4]` set exactly one record. These two answers in
[`cases.json`](../examples/terminal/records/cases.json) select `record-high`
from 46 possibilities. The project scan finds four matching layouts.
Only `record_high` passes a temporary Lean check for that requirement.
The other functions track lows or count ties.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/records" first-proof
cd first-proof
theseus spec --infer-keyed --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
# Try the requirement against the four definitions before choosing a name.
theseus catalog --project --examples cases.json --try 4
theseus start --target highs --function record_high --infer-keyed --examples cases.json --preview
# Review the objective, its domain and the tie rule.
theseus start --target highs --function record_high --infer-keyed --examples cases.json
theseus check --target highs
```

Read `verification/highs/Spec.lean` for the universal claim and the
two example lemmas. In `Proof.lean`, `Audit.recordAt` explains when each
reading contributes and `Audit.recordBatches` connects successive batches.
The examples guide selection. The proof covers every input allowed by
the [model and contract](Trust.md). For independent replay, review and
[lock the statement](QueryContracts.md#start-with-an-existing-project)
before running `theseus trust --target highs --expect-lock DIGEST`.

## Verify an in-place transformation

A sensor pipeline drops an error code before handing a shorter buffer to
the next stage. With input `[5,0,-7,0]` and error code `0`, the caller
expects a return of `2` and a buffer of `[5,-7,-7,0]`. Only the first two
cells count as data. This implementation also preserves every original
cell at and after the new end.

Before opening a project, run `theseus spec --infer-transform --json`.
Choose the entry in `question.inputs` matching the C++ signature, then
supply the complete final buffer in `after`. Read the answer from the
requirement. One example selects among 34 contracts.

| Call | Input `xs` | `key` | `expected` |
| --- | --- | --- | --- |
| Void with a buffer and length | `[0,2,1]` | Omit | `null` |
| Integer boundary with an extra scalar | `[1,0,2,1]` | `1` | Returned boundary |
| Void with an extra scalar | `[1,3,4]` | `2` | `null` |

In a C++ project with a compilation database, add `--function NAME` to
inspect the signature and loop layout first. Theseus asks only the question
for that signature. It reports the buffer, length and scalar argument
positions without registering a target. Review those roles before answering.
Each answer includes an example you can copy if it matches your requirement.
For a partition you can choose a different legal ordering. In `tests/terminal/TransformProbe.lean`, Lean verifies
that four cells are necessary for
the twelve boundary operations. Three suffice for each void signature.
Among all triples in the domain of `sort-012`, only `[0,2,1]` separates
all thirteen operations that take just a buffer and length.

A short example can identify the operation and still allow the original
buffer as a result. For example, `zero-key` on `[1,3,4]` with key 2
has no match. If `unchangedAllowed` is true, inspect `effectExample`.
On `[1,3,2,4]` with key 2, `zero-key` must return `[1,3,0,4]`. Confirm
the extra row against the requirement before adding it to the file.

On `[1,0,2,1]` with key `1`, both `keep-lt` and `partition-lt` return `1`
and move `0` to the front. The stable filter leaves the rest untouched,
giving `[0,0,2,1]`. The partition has to preserve both copies of `1`.
One legal output is `[0,1,2,1]`.

Try the [34 functions](../examples/terminal/transform/transform.cpp)
from a fresh directory with the SDK on PATH.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
cp -R "$sdk/examples/terminal/transform" my-buffer
cd my-buffer
theseus spec --infer-transform --examples cases.json --json
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
theseus start --target compact --function drop_code --infer-transform --examples cases.json --preview
# Review the filter, the returned length and the unchanged suffix.
theseus start --target compact --function drop_code --infer-transform --examples cases.json
theseus check --target compact
theseus start --target reverse --function mirror_samples --transform reverse
theseus start --target colors --function sort_codes --transform sort-012
theseus check --target colors
theseus start --target split --function split_below --transform partition-lt --preview --json
theseus start --target filter --function keep_below --transform keep-lt
theseus check --target filter
theseus start --target turn --function rotate_left --transform rotate-left
theseus check --target turn
theseus spec --infer-transform --function clamp_min --json
printf '%s\n' '[{"xs":[1,3,4],"key":2,"after":[2,3,4],"expected":null}]' > floor.json
theseus start --target floor --function clamp_min --infer-transform --examples floor.json
theseus check --target floor
```

The [examples](../examples/terminal/transform/cases.json) select `remove-key`.
The generated `Spec.lean` stores a theorem `Audit.sampleN` for each one.
Each theorem confirms a legal result for that input. A partition example
does not require the C++ code to produce that exact order.
`App.result` is the separate universal proof about the function.

| Selector | C++ signature | Promise to the caller |
| --- | --- | --- |
| `reverse` | `void(int*, int)` | The second argument is the length. The entire slice is reversed. |
| `sort-012` | `void(int*, int)` | Sort zeros, ones and twos in ascending order with all multiplicities intact. Other inputs are outside the domain. |
| `delay` | `void(int*, int)` | Shift one place right. Keep the first cell and drop the last value. `[4,7,9]` becomes `[4,4,7]`. |
| `rotate-left` | `void(int*, int)` | Move the first value to the end. `[4,7,9]` becomes `[7,9,4]`. |
| `rectify` | `void(int*, int)` | Replace negatives with zero and preserve nonnegative readings. |
| `number-rows` | `void(int*, int)` | Assign consecutive IDs starting at one. |
| `reflect` | `void(int*, int)` | Mirror the left half onto the right. Keep the middle cell for odd lengths. `[4,7,9]` becomes `[4,7,4]`. |
| `pair-min`, `pair-max` | `void(int*, int)` | Take the smaller or larger of each original pair of neighbors at the left position. Preserve the last value. |
| `mark-rise`, `mark-fall`, `mark-change`, `mark-equal` | `void(int*, int)` | Write 1 at the left position for a strict rise, strict fall, change or tie, respectively. Write 0 for other pairs and at the last position. |
| `zero-prefix`, `zero-suffix` | `void` result, one `int*` and two `int`s | Zero indices `j < key` or `j ≥ key`, respectively. Preserve all other cells. |
| `index-prefix`, `index-suffix` | Same as zeroing | Write the original zero-based index to the selected cells. Preserve all other cells. |
| `zero-key` | Same as zeroing | Zero each original match and preserve every nonmatch. |
| `fill`, `classify` | Same as zeroing | Fill with the key, or map each original value below the key to 0 and all others to 1. |
| `clamp-min`, `clamp-max` | Same as zeroing | Apply a lower or upper limit, respectively. Values already within the limit are preserved. |
| `remove-key`, `keep-key` | `int` result, one `int*` and two `int`s | Keep all nonmatches or all matches, respectively, in input order. Return their count. Cells from that boundary onward have their original values. |
| `keep-lt`, `keep-le`, `keep-gt`, `keep-ge` | Same parameter types as removal | Keep values satisfying `<`, `≤`, `>` or `≥` the key in input order. Return their count and preserve the original suffix. |
| `partition-lt`, `partition-le`, `partition-gt`, `partition-ge`, `partition-eq`, `partition-ne` | Same parameter types as removal | Return the split index. Exactly the values satisfying `<`, `≤`, `>`, `≥`, `=` or `≠` the key go before the split. Preserve every value with its multiplicity. Order within each side is unrestricted. |

For keyed transforms the preview reports argument roles in declaration
order. Here `split_below` takes the key first. Review the inferred length
and the number of private slots. Index limits are signed. A negative limit
selects an empty prefix and the entire suffix. A generated file still
needs a proof check.

The planner accepts a single supported `while` or `for` loop with
initialized integer locals. For example, this loop implements `clamp-min`.

```cpp
void raise_floor(int* data, int n, int limit) {
    for (int i = 0; i < n; ++i) {
        if (data[i] < limit) data[i] = limit;
    }
}
```

A cursor can also be declared before `for (; i < n; i++)`. The proof
runs the increment on each path through the body before checking progress.
Use `i++` or `i--` only where the old value is discarded. Integer results
need a final return outside the loop. Mutable `break` and `continue` are
unsupported. The loop tests in `tests/terminal/transform_for.py` include countdown,
compaction and both `i + 1 < n` and `n > 1 + i` for adjacent pairs.
The planner tries signed bounds for arithmetic in the condition and
checks them at entry and on every iteration. For `i + 1 <= n`, a loop
that reaches `i == n == 2147483647` still has to evaluate the addition.
Its safety obligation stays open.

The claim needs an allocated slice even for zero elements, a length up
to `2147483647` and space for the private slots. It returns ownership of
the same slice. For restricted updates, inspect `modifies` and the
`outside` predicate in the claim. The proof planner checks the write
region at stores. The public preservation guarantee compares entry and
return values. It makes no assertion about intermediate writes. Review
`verification/compact/Spec.lean`, run `theseus lock --target compact --json`
and pass the reviewed digest to
`theseus verify --target compact --expect-lock DIGEST`.
The `library` profile replays the project modules with `leanchecker`.
The semantic `trust` command and query archives require a different profile.

### Check changes between consecutive readings

Suppose a device marks where readings increase. `[1,0,2,1]` should become
`[0,1,0,0]`. This identifies `mark-rise`, but leaves equality untested.
The second example checks a tie. Use the project above to prove the rule
for arbitrary lengths, including an empty buffer.

```sh
printf '%s\n' '[{"xs":[1,0,2,1],"after":[0,1,0,0],"expected":null},{"xs":[7,7],"after":[0,0],"expected":null}]' > rises.json
theseus start --target rises --function mark_rise --infer-transform --examples rises.json
theseus check --target rises
```

With only the first row, `theseus spec --infer-transform --examples rises.json --json`
reports a unique contract and `"missingComparisons":["tie"]`. With both
rows the list is empty. Inspect `Audit.comparisons` in `Spec.lean`.
A single `[0,2,1,1]` input also covers a rise, fall and tie.
`Audit.countOnes` proves that counting the marks recovers the value of
the `pair-rises` query on the original input.

`pair-min` on `[3,2,1]` gives `[2,1,1]`. Traversing the same assignments
backwards reads updated neighbors and produces `[1,1,1]`. The
regression test in `tests/terminal/refute_void.py` gets a counterexample at
index 0 and compiles the resulting C++ check. For a strict rise changed to
a non-strict one, `refute-transform --from-boundaries` exercises the tie
even if the reviewer only recorded the first example.

### Run a locked target in CTest

Once the target is registered, lock it and retain the reviewed digest in
your CI configuration. The installed CMake package registers
`theseus verify --target compact --expect-lock DIGEST` as a CTest test.
This works for other registered proof targets too.

```cmake
enable_testing()
find_package(Theseus CONFIG REQUIRED)
if(DEFINED COMPACT_LOCK)
  theseus_verify_target(compact LOCK "${COMPACT_LOCK}")
endif()
```

```sh
cmake -S . -B build -DCMAKE_PREFIX_PATH="$sdk" -DCOMPACT_LOCK="$DIGEST"
ctest --test-dir build -R '^theseus\.compact$' --no-tests=error --output-on-failure
```

The guard permits initial configuration before the first lock. Require
the digest in CI and fail if no test is selected. The test runs in
`PROJECT_SOURCE_DIR` by default. An optional `WORKING_DIRECTORY` is
relative to the CMake directory registering it. A stale translation,
wrong digest or failed proof fails the test. The helper leaves the
reviewed files unchanged. Use `refute-transform` separately for diagnosis
because finding a counterexample is a successful search.

### Refute a changed transformation

Keep the digest from the `compact` lock. In the example copy of
`transform.cpp`, add an `else` branch after the increment of `kept`
inside `drop_code`. The function will still return the right count.

```cpp
if (values[read] != code) {
    values[kept] = values[read];
    ++kept;
} else {
    values[read] = 7;
}
```

Run the search **before** refreshing the import. Substitute the original
lock for `DIGEST`. For the second command use the new `refutationLock`
from a `counterexample` response. Keep the changed source in place for replay.

```sh
theseus refute-transform --target compact --expect-lock DIGEST --values '[-2]' --max-length 1 --out evidence --json
theseus verify --target compact --bundle evidence --expect-lock REFUTATION_DIGEST
```

On `[-2]` with key `-2`, the returned length is zero. Cell 0 must still
hold `-2`. The proof shows the model can read `7` there after the call,
which contradicts every permitted output. The bundle's `verified` status
confirms the **refutation**. The original target stays untouched. The
`regression_cpp` predicate tests just this observation and accepts a
function pointer such as `theseus_regression(drop_code)`. Review the
fixture before running it on native code.

You can also test exactly the inputs you reviewed, even if the JSON file
has since changed. Use `theseus refute-transform --target compact --expect-lock DIGEST --from-examples --json`.
On a confirmed discrepancy, `origin.sample` identifies the zero-based
row in the locked spec. For partitions the recorded output illustrates a
legal order. Another order is fine if it satisfies the same contract.

Try a second edit from the original source by changing `!= code` to
`== code` and choosing another output directory. This time the return
itself is wrong. An `inconclusive` search leaves correctness open.

A partition may reorder elements on either side. Consider `split_below`
with pivot `0` and input `[1,0]`. A broken loop returns the correct split
of zero but overwrites the second value, leaving `[1,1]`. Each position
can legally hold `1`. The regression test in `tests/terminal/refute_multiplicity.py`
shows how to catch the lost zero by counting occurrences after a single call.
Its witness is `{"kind":"multiplicity","xs":[1,0],"key":0,"value":1,"observed":2,"expected":1}`.
The generated C++ predicate accepts every ordering with the required count.

To test edge cases without choosing a search alphabet, inspect
`theseus spec --transform index-prefix --json` and run
`theseus refute-transform --target stamp --expect-lock DIGEST --from-boundaries --json`
on a locked `index-prefix` target named `stamp`. With limit 1, a function
that writes zero everywhere in the prefix agrees with the requirement.
The built-in case `[7,8,9]` with limit 2 exposes the mistake at index 1.
Find that input in `boundaryExamples` at `origin.boundary`.

For void operations the witness names a cell. With a scalar argument,
`region` distinguishes a changed protected cell (`preserved`) from an
incorrect result in the selected region (`updated`). For example,
changing `cursor < limit` to `cursor <= limit` in `index_prefix` changes
cell 1 of `[8,7,9]` at limit 1 from 7 to 1. The
regression test in `tests/terminal/refute_update.py` replays the
counterexample and compiles the generated C++ check.

For a void example without a scalar, lock
`colors` before changing `values[scan] < 2` to `values[scan] <= 2`.
Then run `theseus refute-transform --target colors --expect-lock DIGEST --json`
with that lock. On `[2,1]`, cell 0 holds `2` where the sorted result
requires `1`. The search checks only inputs in the locked domain.
See the [search bounds and replay fields](TerminalAPI.md#mutable-counterexamples).

## Quickstart

For a count or binary search you can [generate both author files from a
named contract](QueryContracts.md) without writing Lean. The walkthrough
below shows how to edit them by hand and explore unfinished goals.

Find the first index whose element is at least the key, or the length when
none qualifies. Require sorted signed integers, preserve the input and allow
duplicates and empty views. This exercise starts with just C++ and CMake.

```sh
theseus doctor
sdk=$(dirname "$(dirname "$(command -v theseus)")")
app=$(mktemp -d)
cp "$sdk/examples/terminal/search/"{CMakeLists.txt,search.cpp} "$app/"
cd "$app"
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
theseus init
theseus inspect
theseus inspect --function 'lower_bound(int const*, int, int)' --target search
theseus generate
theseus check
```

Expect exit 2 and an open contract. Inspect `verification/search/Spec.lean`.
The candidate layout binds a pointer, length and key, in that order. Confirm
against the selected declaration. The six private slots cover three parameters
and three locals. A caller supplies a live slice, enough room and ordinary
read-only arguments. A return must preserve all old blocks and retire the
private slots. [The call model](TerminalProof.md) explains the quantifiers.

Edit **Spec.lean**. Delete the draft comments. Keep the layout and contract.
Replace the two definitions below. The reference model scans from the left.

```lean
def allowed (xs : List Int) (_ : Int) := xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)
def objective (xs : List Int) (key : Int) : Nat := xs.findIdx (fun x => decide (key ≤ x))
```

In **Proof.lean**, keep the generated imports, namespace, `open`, `abbrev spec`
and `cpp_readonly_plan selected`. Replace the theorem through `end App` with

```lean
cpp_readonly_prove selected

theorem result : Claim program := by
  cpp_inspect

end App
```

The plan command shows the proposed loop and ordinary Lean script in
`proposals`. The prove command checks the plan and defines `correct` in this
namespace. It can fail. You can replace either command with your own Lean.

```sh
theseus lock
theseus goals --json
theseus session
```

Send these lines one at a time. There is a single focus, so its ID is optional.

```jsonl
{"op":"state"}
{"op":"try","tactic":"assumption"}
{"op":"try","tactic":"intro c"}
{"op":"try","tactic":"exact correct"}
```

The first attempt fails. The second exposes the view and remaining universal
premises. The last gives `checked` and a fork. Replace FORK with that response's
`fork` string. The edit is written only on commit.

```jsonl
{"op":"commit","from":"FORK"}
{"op":"close"}
```

Alternatively, just replace `cpp_inspect` with `exact correct` in the proof.
Now check the edit and verify the complete result in fresh processes.

```sh
theseus check --changed
theseus verify --target search
theseus replay --target search --json
```

Expect `verified` for `App.result : App.Claim App.program`. Read the
specification to see **which property** that says. A verified weak property
can still miss a bug. No compiler or binary equivalence is claimed.

## Diagnose a loop invariant

An agent is proving that [`count_equal`](../examples/terminal/search/search.cpp)
returns the number of occurrences of `key` in an array. Each iteration reads
`data[i]`, adds one to `count` on a match, and increments `i`. Which facts
must the agent keep at the top of the loop to justify the return value?

Run the [example](../examples/terminal/search/invariant/run.py) from the SDK
or repository root after the build. It needs Python 3 and the tools above.

```sh
python3 -B examples/terminal/search/invariant/run.py
```

The script builds the C++ file, imports `count_equal` with Clang and locks
the [existing contract](../examples/terminal/search/count/Spec.lean). It
leaves out the existing C++ proof. In each draft `theseus goals --json`
shows the exact obligation still open in `App.result`. Theseus tries ten
pairs `(i, count)` satisfying `count ≤ i ≤ 3` for `[7, 4, 7]` and key `7`.
The expected result is 2. An invariant is a claim about every state it
admits, so the search includes states the running program never visits.

| Agent's candidate | What Theseus finds | Next edit |
| --- | --- | --- |
| `count ≤ i ≤ size` | At `i = 3`, the loop can exit under this assumption with `count = 0`. | Require the right result at exit. |
| Bounds plus the right result at exit | At `i = 2` it still permits `count = 0`. Reading the last 7 gives `count = 1`, violating that new requirement. | Rule out the bad state **before** the last read. |
| Bounds plus `count = matches in data[0:i]` | The search finds no failure on these ten heads. | Prove initialization, preservation and exit for all allowed inputs. |

The second report gives the agent a concrete test for its next candidate.
After reading `[7, 4]`, every valid invariant for this problem must accept
`(2, 1)` and reject `(2, 0)`. [`App.distinguish`](../examples/terminal/search/invariant/Proof.lean)
proves this using the entry and step laws and the generated exclusion
theorem. Before introducing the prefix candidate the script independently
rebuilds and replays both refutations with `leanchecker` in `diagnosis/`.
That directory has no `App.result` or solution. The two rejected candidates
say nothing about whether the C++ program has a bug.

To try your own repair, run with `--until exitOnly` and change to the
printed project directory. Edit `verification/count/Proof.lean`, add your
candidate and [check it](TerminalAPI.md#invariant-diagnostics), and use
it in `viaInvariant`. Run `theseus goals --json` again. You can also stop at
`bounds` or `prefixCount`. Drafts and replies stay in the project root.

The candidates and the deterministic loop model are written by hand.
[`viaInvariant`](../examples/terminal/search/invariant/Model.lean) proves
that the three laws plus the bounds suffice for the imported C++ loop.
The final stage proves those laws for prefix counts and runs `theseus replay`
with the original lock. This is a library contract for valid input views,
length at most `INT_MAX` and space for five private slots. It includes
preservation of the caller's memory.

## Discover the missing observation

Run these examples from the SDK or checkout root. Add `--open` to either
command to keep the universal validity goal open and edit the draft.

```sh
python3 -B examples/terminal/search/discovery/run.py
python3 -B examples/terminal/search/discovery/run.py --target binary
```

**Counting.** Can any formula using only the scalar locals, the current
element and even the expected return value work? After one read of
`[7,4,4,7]`, a valid invariant must allow `count = 1`. On `[4,4,7,7]`,
allowing that same count at the same index would force the final answer
3. Every observation in the question agrees, including the expected
answer 2. Lean rules out the entire class of formulas. Theseus then tries
the objective on array segments and learns `count = matches(take i)`.
The [proof](../examples/terminal/search/discovery/Proof.lean) uses that
generated predicate for every allowed input.

**Binary search.** With the same learner, measurements of `lo`, `hi`, `mid`
and the required answer suffice to discover the two comparisons
`lo ≤ answer` and `answer ≤ hi`. The
[proof](../examples/terminal/search/discovery/binary/Proof.lean) rules out
using either comparison alone, even with arbitrary logic over that bit and
the three locals. A separate theorem excludes all single comparisons in
the chosen language.

Each run writes `open.lean`, `open.json`, `diagnosis/replay.log` and a live
`session.jsonl` trial. The session tries `constructor` without saving it.
Only then does the runner supply the example's handwritten universal proof
and request `replay` against the original lock. See the
[agent protocol](TerminalAPI.md#invariant-diagnostics) for field meanings.

## Authoring another contract

The generated files give a starting point for read-only scalar loops, void
slice updates and single-argument scalar functions. Review every inferred
role. A generic draft contains `False` where a semantic claim is needed.
Keep the top-level names and use any supported predicates, lemmas, invariants
or direct rules. The read-only interface takes a predicate on the original
list and integer key, and a natural-valued objective. Standard Lean list
operations include `List.findIdx`, `List.count`, `List.countP` and `List.take`.
The automation handles selected interval searches and prefix folds. Establish
a domain example separately with a theorem `App.nonempty : allowed [1] 2` if
that is an admitted input. `theseus audit` checks the witness's scope.

- [Command and protocol reference](TerminalAPI.md) covers project ownership, flags and the interactive debugger.
- [Worked repair](TerminalProof.md) follows the search proof into both branches, a source edit and a fresh replay.
- [Troubleshooting](TerminalTroubleshooting.md) covers missing inputs, open goals, stale state and proof repairs.
- [Compilation databases](CompilationDatabase.md) and [selection](Selection.md) cover configurations, overloads and lifetime.
- [Calendar and ring](Calendar.md) verify original upstream methods.
- [Independent tasks](Tasks.md) shows how to link a provider and client and split an in-place loop.
- [Playback](Playback.md) and [contract audit](ContractAudit.md) distinguish an open proof from a counterexample.

## Build the SDK once

From a checkout with the toolchain in `lean-toolchain` and the dependencies
in `lake-manifest.json` installed locally, run these commands at the repository
root. The installer requires a new directory. It packages the CLI, the compiled
imports of the `Theseus.SDK` module, the terminal examples, their guides
and [third-party notices](../THIRD_PARTY_NOTICES.md).

```sh
lake build
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk"
export PATH="$sdk/bin:$PATH"
theseus doctor --json
```

### Include standalone model theorems

The default SDK includes the execution model, the interpreter, program
logic and proof automation. If a proof uses standalone properties such as
`Theseus.Memory.pointer_roundtrip` or `Theseus.chain_projection`, build
the additional library and install both into a new directory.

```sh
lake build theseus Theseus.SDK Theseus.ModelLaws
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk" --with-model-laws
export PATH="$sdk/bin:$PATH"
```

Add `import Theseus.ModelLaws` to the proof that needs these theorems.
The extended installation has its own tool identity. Keep the same
installation for locking and replay.

### Toolchain

The SDK uses the pinned Lean toolchain, `leanchecker`, `clang++-22`,
`sha256sum`, `timeout` and `diff`. Record the SDK version and the source and
build directories. After moving a build, select the declaration again
and review the new lock.
