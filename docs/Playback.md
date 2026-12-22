# From a bad loop fact to a checked witness

Use an [installed terminal SDK](Terminal.md), CMake, Ninja and Clang 22.
The bundled experiments use independent scratch applications, ordinary Lean
and no extra packages. Set `SDK` to the installation prefix. Run them on
trusted sources. The optional native step compiles and executes project code.

```sh
export PATH="$SDK/bin:$PATH"
bash "$SDK/examples/terminal/playback/check.sh"
```

The script prints the output directory. Read `Correct/result.json`,
`LessEqual/result.json` and `Constant/result.json` there. Each contains the
actual command entry, source signature, contract lock digest, checked
witness statement, regression source, independent replay modules and separate
native observation. Read each `verification/search/Spec.lean` for the full claim.

## Check just the original

```sh
example="$SDK/examples/terminal/playback"
work=$(mktemp -d)
cd "$work"
cp "$example"/{CMakeLists.txt,search.cpp} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus init
theseus inspect --target search --function 'lower_bound(int const*, int, int)'
theseus generate
dir=verification/search
cat "$example/Intent.lean.in" "$example/Correct.lean.in" > "$dir/Spec.lean"
cp "$example"/{Evidence,Search}.lean "$dir/"
cp "$example/Strong.lean" "$dir/Proof.lean"
printf '%s\n' '{"schema":1,"value":7,"key":7,"observed":0}' > "$dir/playback.json"
theseus lock
theseus playback --json
theseus playback --native --json
theseus audit --json
```

The two files ending in `.lean.in` are ordinary Lean fragments of the
author-owned specification. Each variant has its own explicitly named
conclusion and lock. The common definitions of the allowed domain,
arguments, ownership and first-index property are identical. Read
`Correct/assessment.json` in the scripted run for the [domain audit](ContractAudit.md),
including the witness `App.allowed [7] 7` and the counterexamples below.

For an input list `xs` the answer is the first index with `key ≤ xs[i]`,
or the length when none qualifies. Require signed int32 length and key
and a nondecreasing input. The view supplies the live int slots, runtime
memory and a valid base block index. The empty case needs no elements.
The caller has room for six private slots. For every valid gathered argument
stack, order and continuation, the checked invocation returns a fitting int,
preserves every original block and retires its private slots. The array may
contain duplicates. The bound on new slots is shared with the constant
mutant, so its lower consumption cannot explain a refutation.

### Three failures with different meanings

1. **Projected exit.** In `Strong.lean`, `Audit.abstractExit` checks the state
   `lo = hi = 1` on `[7]`, key 7. The bounds hold and the guard is false.
   Returning 1 violates the first-index property. This refutes the implication
   from bounds and exit to the result. The actual imported call returns 0.
   `Search.lean` strengthens the loop fact to
   `lo ≤ answer ∧ answer ≤ hi ∧ hi ≤ xs.length`. The initialization proof
   uses the bound on findIdx. Under the guard the midpoint lies in
   `[lo, hi)`. By sortedness, a small midpoint implies all earlier elements
   are small, so the specified answer exceeds mid. Otherwise the answer
   is at most mid. Both updates preserve the fact and decrease `hi - lo`.
   At exit the two bounds coincide. The exact proof checks every branch
   and every permitted order. The permitted calls on `[1]` and `[3]`
   with key 2 give different results. No unconditional comparison follows
   from the midpoint bounds alone.
2. **Bad implementation.** The `LessEqual` application changes the comparison
   to `data[mid] <= key`. On the defined input `[7]`, key 7, equality now
   enters the increment branch. Its formal result is a conjunction of
   a permitted trace to 1 and the negation of the full query.
   The same native regression fails here and passes on the original.
3. **Insufficient public promise.** A constant-zero provider satisfies
   `Query program weak` for every allowed input. In `Evidence.lean`,
   `Audit.contractGap` exhibits a value the weak postcondition permits that the
   caller cannot accept. At `[1]`, key 2, the legal return 0 disagrees
   with the required 1. The `Constant` theorem proves the weak law, the
   permitted trace and the negation of the full law together. The original
   provider proves `Query program first` and the conditional caller uses
   precisely that stronger law. The mutable companion `Audit.sortedLoss` proves
   that `[0,0]` is sorted and cannot be a permutation of `[2,1]`.
   The [flag exercise](Tasks.md) checks the two requirements together on
   actual in-place updates.

### What playback checks

The protocol is `theseus.project/v1`. The request file is
`verification/<target>/playback.json`. Its schema 1 has three signed 32-bit
integer fields. `value` is the only element, `key` the search key and
`observed` the proposed result. The command supports the direct free
signature above. To try another checked input, use

```sh
printf '%s\n' '{"schema":1,"value":1,"key":2,"observed":1}' > "$dir/playback.json"
theseus playback --json
```

A compact selection of fields from the original `[7]` run is

```json
{
  "schema": "theseus.project/v1",
  "status": "played",
  "model": "matching_sample",
  "input": {"schema": 1, "value": 7, "key": 7, "observed": 0},
  "expected": 0,
  "observed": 0,
  "native": {"status": "passed", "actual": 0, "exit": 0, "diagnostic": ""}
}
```

The command runs final checking with one additional, independently replayed
`TerminalWitness` unit. That unit must obtain the exact typed trace from
`App.result` itself or a supported conjunction projection (`.1`, `.2`,
`.2.1`, `.2.2.1`, `.2.2.2.1`). The Lean type is

```lean
Reaches App.program .all
  (Playback.start App.symbol (Playback.singleton 7) 7)
  (.final (.normal 0))
```

The theorem records one permitted execution of the invocation with already
evaluated arguments. The reusable `Playback.witness` rule proves it by
kernel reduction of the existing evaluator followed by `run_sound`.
`Playback.returns` rules out an incompatible all-orders result on the
same state. The JSON alone cannot assert a trace. Requesting 1 instead
of 0 at the same input fails with `rejected`. The independent mathematical
answer on a singleton is 1 exactly when its value is less than the key.

`played` records completion of this model check. The model field is
`matching_sample` or `witnessed_mismatch`. Inspect the locked claim before
drawing broader conclusions. The regression text is in `regression_cpp`.
With `--native` the tool compiles that text and links it with the actual
source compiled using the selected options. It executes the resulting
program in a temporary directory. Native status is `disabled`, `passed`,
`regression_reproduced`, `different_observation`, `compilation_failure`,
`budget_exhausted` or `inconclusive`. No native result contributes to
the theorem. Use the default model-only command for undefined, untrusted
or order-sensitive cases. Native linking here requires a single translation
unit with an externally visible C++ function and no competing main.

### Controls run on the installed CLI

One local development run, including the full audit and independent
replay. These are scripted checks with known solutions. Kernel times
are milliseconds for the replay command across all modules. The source
checkout includes the individual observations and a second run with the
optional domain assessment in `verification/terminal/upstream-playback.json`.

| Change | Model | Native | Kernel ms |
| --- | --- | --- | ---: |
| Original `<`, [7], key 7 | 0, exact law proved | 0 | 3567 |
| `<=`, [7], key 7 | 1, exact law refuted | 1 | 2676 |
| Constant, [1], key 2 | 0, weak law proved, exact law refuted | 0 | 2649 |
| `key > data[mid]`, [7], key 7 | 0, same exact law after repair | 0 | 3726 |

The equivalent comparison first left `⊢ Ty` under the guard. The repair
adds `case guard => exact .bool` after `cpp_scalar_if`. The script updates
the source version while preserving the specification and checks again.
The equivalence here concerns the requested return and preserved inputs,
without a claim about identical traces. Reducing the witness fuel to zero
leaves a failed numeric replay obligation (`lean_error`) and no new evidence
about program correctness. Adding `int invalid = ;` produces a Clang
`import_failure` before proof checking. These last two cases are distinct
from witnessed mismatches.
