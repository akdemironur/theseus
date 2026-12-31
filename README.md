# Theseus

Theseus is a formal C++20 operational semantics and verification tool built in
Lean 4. It translates C++20 from your CMake build via Clang 22 into an
executable Lean 4 model and produces kernel-checked **impossibility proofs**
alongside standard verification:

- **Patch impossibility & localization:** prove no C++ replacement body of any
  length inside an editable function can satisfy a specification, certify the
  exact minimum extra bits required across a call boundary, and prove which
  functions are mandatory edit sites ([docs/Repairability.md](docs/Repairability.md)).
- **Open-proof loop impossibility & discovery:** refute weak loop invariants,
  prove observation and operator-language impossibility, and prove symbolic
  `min(i, n - i)` read-cost lower bounds *while `App.result` is still open* —
  before the C++ code is proved ([docs/InvariantDiscovery.md](docs/InvariantDiscovery.md),
  [docs/InvariantDiagnosis.md](docs/InvariantDiagnosis.md)).
- **ISO C++20 semantics & independent replay:** catch signed overflow UB,
  unspecified argument evaluation orders, heap/UAF bugs, and exception-rollback
  issues, and replay every claim independently in `leanchecker` against a
  standalone 20-module `core/`.

- **Interactive showcase:** [akdemironur.github.io/theseus](https://akdemironur.github.io/theseus/)
- **Documentation map:** [docs/README.md](docs/README.md)

## Can 8-bit alpha blending be associative?

[Give Theseus a C++ expression](examples/alpha/README.md) and let every
ordered pair of bytes choose whether to round up or down. Theseus finds
a rule that makes all 4,861,946,401,452 groupings of 26 identical layers
at alpha 3/255 agree. It proves no rule works through 27 and rules out
an associative table on the full byte domain. Each merge keeps one byte.
[Explore the last two sequences](site/alpha/index.html).

## Every input passed. Theseus still found a bug.

[This three-pixel C++20 filter](examples/order/README.md) passed all
16,777,216 byte triples with GCC and Clang. Given one seed and the name of
a C++ reference function, Theseus generated the expected outputs, found a
legal execution returning 75 instead of 100, and proved that no argument-only
rewrite of the callee can fix it. Sequencing the reads drops the required
extra information from two bits to zero on the six permutations.
[Interactive article source](site/order/index.html) or [see a PyTorch case](examples/bfloat/README.md).

## Quick look: `examples/frame/`

A 10-line network frame bounds check ([`examples/frame/`](examples/frame/))
shows both silent `-O2` UB and callee repairability impossibility:

```bash
# 1. Signed addition: passes -O0 tests, Clang 22 -O2 deletes `total >= 0`
#    via `add nuw nsw` (2 GB accepted into 1 KB). Theseus catches the UB:
theseus --all examples/frame/frame_ub.cpp        # ub ...:9:25: signed integer overflow

# 2. Unsigned wraparound: 16u + 4294967280u wraps to 0u <= 1024u, colliding
#    with valid (0u, 0u, 1024u) at check_bounds(0u, 1024u):
theseus --all examples/frame/frame_unsigned.cpp  # ok 1

# 3. Overflow-free caller check: header <= cap && payload <= cap - header:
theseus --all examples/frame/frame_fixed.cpp     # ok 0
```

Because both `(0u, 0u, 1024u)` and `(16u, 4294967280u, 1024u)` arrive at
`check_bounds(0u, 1024u)`, `theseus repairability` proves **no C++ body of any
length** inside `check_bounds` can satisfy both inputs; `theseus requirements`
proves 1 extra bit (carry flag) is the exact minimum channel width; and
`theseus localize` proves `accept_frame` is a mandatory edit site.

## How the CMake workflow works

For an agent, the SDK includes a [portable Theseus skill](skills/theseus-verify/SKILL.md).
Give it the requirement and the path to `$sdk/skills/theseus-verify/SKILL.md`.
For example, ask it to prove that an array query counts all readings from
zero through the limit, preserves input and handles an empty array.

Try [one proof and one counterexample](docs/QueryContracts.md#try-a-proof-and-a-counterexample-in-one-run)
with the installed SDK on `PATH`. The demo infers a sensor filter from five
examples, checks it against a reviewed statement, then finds a one-character
error in a second project. It leaves a C++ regression test and both Lean proofs.

```bash
sdk=$(dirname "$(dirname "$(command -v theseus)")")
python3 "$sdk/examples/terminal/readings/demo.py" my-first-proof
```

For unsorted data, Theseus can [infer the operation and its predicate](docs/QueryContracts.md#infer-both-the-operation-and-the-filter)
from examples. It compares counts, first matches, last endpoints, trailing
misses and longest uninterrupted runs. Try the [sensor example](examples/terminal/streaks)
without a build.

```bash
theseus spec --infer-scan '[0]' --examples examples/terminal/streaks/cases.json
```

The examples pick the longest run of readings from zero through the
limit. See [how to prove it and catch a missing reset](docs/QueryContracts.md#prove-the-longest-stretch-of-valid-readings).

Which reading does the caller want when two match? The [lookup example](docs/QueryContracts.md#distinguish-the-first-and-last-valid-readings)
uses four answers to choose the filter and the occurrence. Prove both
C++ implementations and compare their contracts on a repeated value.

```bash
theseus spec --infer-index '[0]' --examples examples/terminal/lookup/cases.json
```

To sum just the entries in a range, try the [adjustments example](docs/QueryContracts.md#try-the-adjustments-example-in-the-sdk).
Two answers select the inclusive range from 78 candidate filters.
The proof checks every partial sum, including when later adjustments
would cancel an overflow.

```bash
theseus spec --infer-sum '[5]' --examples examples/terminal/adjustments/cases.json
```

For a signed accumulator, run `theseus spec --infer-fold`. A single
example distinguishes minimum, maximum, sum and [product](docs/QueryContracts.md#multiply-in-order). The [balance example](docs/QueryContracts.md#add-signed-adjustments-to-a-starting-value)
shows how Theseus proves that every intermediate addition fits, even
when later changes cancel. The planner accepts [scoped C++ for loops](docs/QueryContracts.md#proving-a-for-loop-in-place).

In an existing Clang 22 build, one command can
[generate the Lean spec and proof](docs/QueryContracts.md) for a supported query.
The C++ stays unchanged. Try it with [search.cpp](examples/terminal/search/search.cpp)
after exporting the compilation database.

```bash
theseus start --target search --tu search.cpp --function lower_bound --contract lower-bound
theseus check --target search
# Review the generated Spec.lean, including sortedness, argument roles and memory conditions.
theseus lock --target search --json
theseus trust --target search --expect-lock DIGEST  # insert the reviewed lock digest
```

After editing the C++, [check the change](docs/QueryContracts.md#check-a-change-in-ci)
before refreshing the import. The command exits successfully only for a
proof on the current code. A verified counterexample includes the failing
input and a replayable refutation. An open question blocks the change.

```bash
theseus check-change --target search --expect-lock DIGEST --out evidence/search --json
```

To [check another checkout](docs/QueryContracts.md#check-a-fresh-checkout-without-registering-a-target),
pack the reviewed requirement once. The receiving project only needs its
Clang compilation database, the SDK, the package and the approved digest.

```bash
# Original project
theseus pack-query --target search --expect-lock DIGEST --out search.query.json
# Fresh build, with the transferred file
theseus check-query --function lower_bound --tu search.cpp --from-query search.query.json --expect-lock DIGEST --json
```

The installed SDK also supports [CTest](docs/QueryContracts.md#run-from-ctest).
After `find_package(Theseus CONFIG REQUIRED)`, register a test with
`theseus_check_change(search LOCK "${REVIEWED_LOCK}")`.

Run `theseus catalog --project --json` to [rank candidate loops across a build](docs/TerminalAPI.md#rank-candidates-across-a-project).
For one file use `theseus catalog --tu src/readings.cpp --json`.
With independent examples, `theseus catalog --project --examples cases.json --try 4`
tries a single inferred contract against up to four matching definitions.
In the [records example](docs/Terminal.md#first-proof-from-two-examples),
only `record_high` passes the Lean check. No target is registered.

For [in-place C++ loops](docs/Terminal.md#verify-an-in-place-transformation),
run `theseus spec --infer-transform --json` before opening a project.
Choose the input for the function signature. One before-and-after
example then distinguishes the intended operation among 34 contracts.
For example, `[1,3,4]` with limit `2` becoming `[2,3,4]` selects
`clamp-min`. The proof also covers preservation of every reading at or
above the limit. After review,
[register a CTest proof](docs/Terminal.md#run-a-locked-target-in-ctest)
with `theseus_verify_target(compact LOCK "${REVIEWED_LOCK}")`. If a
change breaks the contract, `refute-transform --from-examples` can turn
a locked input into a replayable Lean proof and a C++ regression test.

Add `--preview --json` to `start` to inspect both files without writing.
Each new target retains its own build entry. Run `theseus spec --json`
to [distinguish eight contracts in two questions](docs/QueryContracts.md#choose-from-examples)
before selecting any code. The [agent workflow](docs/AgentWorkflow.md)
also covers direct import of twelve Mapnik operators and a checked
counterexample to a one-character change in binary search. For other
properties, use the [manual workflow](docs/Terminal.md).

1. **Build your C++ project normally** with CMake and `-DCMAKE_EXPORT_COMPILE_COMMANDS=ON` using Clang 22.
2. **Import a C++ function:** `theseus inspect` and `theseus generate` resolve types, templates, and overloads through Clang and emit `verification/<target>/Imported.lean` plus starter `Spec.lean` and `Proof.lean`.
3. **Lock and diagnose:** pin the reviewed C++ and `Spec.lean` with `theseus lock`, run `theseus repairability` / `localize` / `requirements`, or step through open proof goals in `theseus session` (`theseus goals --json`, `theseus suggest`).
4. **Verify and replay independently:** `theseus verify` and `theseus replay` re-translate the C++, check the proof, and replay compiled modules in `leanchecker`. Use `theseus trust` to confirm public claims depend only on the standalone 20-module `core/`.

```bash
theseus init
theseus inspect --function 'lower_bound(int const*, int, int)' --target search
theseus generate          # creates verification/search/{Imported,Spec,Proof}.lean
# Edit Spec.lean and Proof.lean as in docs/Terminal.md before locking.
theseus lock              # pins the reviewed C++ source and Spec.lean
theseus verify --target search
theseus replay --target search
```

You can also run Theseus directly on a single `.cpp` file as an interpreter,
including `--all` to explore C++20 evaluation orders and `--trace` to inspect
step-by-step transitions. See [docs/Interpreter.md](docs/Interpreter.md) and
[docs/Terminal.md](docs/Terminal.md).

## Three worked capabilities

### 1. Repairability, localization, and bit bounds (`theseus repairability`)

Instead of letting an engineer or coding agent loop over futile edits inside a
callee, Theseus builds kernel-checked impossibility certificates directly from
C++20 semantics:

- `theseus repairability` proves no C++ replacement body inside the editable
  set can satisfy the required input/output pairs.
- `theseus requirements` certifies exact minimum channel width across a call
  boundary (e.g., proving 0 extra bits cannot work and 1 bit suffices).
- `theseus localize` checks editable subsets and proves which functions are
  mandatory edit sites — including heap-buffer slices (failing closed on freed
  memory / use-after-free) and unspecified C++20 evaluation orders.

See [docs/Repairability.md](docs/Repairability.md).

### 2. Open-proof loop impossibility and invariant discovery

For loops over arbitrary-length arrays like
[`count_equal`](examples/terminal/search/search.cpp#L15-L24), you cannot
pre-prove `App.result` before diagnosing a candidate invariant. Theseus proves
impossibility *while `App.result` is still open*:

| Candidate invariant on `[7, 4, 7]`, `key = 7` | What Theseus proves (while `App.result` is open) |
| --- | --- |
| `count ≤ i ≤ size` | **Refuted (`exit`):** allows exiting at `i = 3` with `count = 0` (`App.boundsFail`). |
| Bounds + correct count at exit | **Refuted (`step`):** at `(i = 2, count = 0)`, reading the final `7` reaches `(i = 3, count = 1)`, exiting wrong (`App.exitOnlyFails.exclude`). Every valid invariant must accept `(2, 1)` and reject `(2, 0)`. |
| Bounds + `count == matches in data[0..i]` | `not_refuted` on the 10 probes (never a proof); universal proof then closes and replays `App.result`. |

Beyond single-candidate refutation (`cpp_check_invariant`), Theseus proves
observation impossibility (`cpp_check_view`), symbolic adaptive read-cost lower
bounds `min(i, n - i)` (`cpp_query_bound`), and operator-language impossibility
followed by automatic discovery (`cpp_learn_invariant`) — e.g. proving no
conjunction over `(=, ≤)` can express a two-ended loop invariant, widening to
`+`, and discovering `total = count + unread` across every traversal policy:

```bash
python3 examples/terminal/search/invariant/run.py --until exitOnly
python3 -B examples/terminal/search/discovery/run.py --target ends
```

See [docs/InvariantDiagnosis.md](docs/InvariantDiagnosis.md) and
[docs/InvariantDiscovery.md](docs/InvariantDiscovery.md).

### 3. Evaluation-order bugs and proof-interface diagnosis

In `first(lead++, lead++)` ([`examples/interface/decoder.cpp`](examples/interface/decoder.cpp)),
left-to-right argument evaluation rejects invalid UTF-8 (`224 128 128`), so a
single-order test passes; right-to-left increments `lead` first and accepts it.
Theseus proves the 61-step failing path and verifies the saved-variable fix
across all 128 C++20 paths.

On the *fixed* C++ function, `scripts/theseus-interface` separates a C++ bug
from an overly narrow proof interface and certifies the cheapest rule repair in
Lean:

```text
gate   insufficient_abstraction   lock 2b1c17829ac9   rules 17fcb915e7d3
  [0] (224, 128) -> 0   557 nodes   15 forks   16 leaves
  ...
  [2] (237, 160) -> 0   1077 nodes   31 forks   32 leaves
  [4] (224, 191) -> 1   557 nodes   15 forks   16 leaves
  current  ∅   cost 0
  incompatible input indices [2, 4]
  minimum  E0, ED   cost 2
  leanchecker  Imported Spec Rules Proof
```

See [examples/interface/README.md](examples/interface/README.md) and
[docs/ProofInterfaces.md](docs/ProofInterfaces.md).

## Build the SDK

Requirements: x86-64 Linux, Lean 4.37.1 (with Lake and `leanchecker`),
`clang++-22`, CMake 3.18+, Ninja, Bash, GNU coreutils and diffutils, and
`unzip`. Lake uses the pinned versions in [lake-manifest.json](lake-manifest.json).

```bash
lake build
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk"
export PATH="$sdk/bin:$PATH"
theseus doctor --json
```

Look for `"status":"ready"` and `"installed":true`. Only build CMake or Lean
projects you trust, since both build systems and Lean metaprograms can perform
I/O.

- **Inspect the C++20 model alone (no external packages):** run
  `(cd core && lake build)`. This builds the 20-module `Theseus.Behavior` core
  from the same sources using only Lean’s `Init` and `Std`. See
  [docs/Trust.md](docs/Trust.md).
- **Full research build (all proofs, applications, and witnesses):** run
  `lake build theseus Theseus`. See [docs/Development.md](docs/Development.md).

## What Theseus models — and where it stops

**Modeled (hosted C++20 on x86-64 Linux, LP64):**

- Integers, bitwise operations, signed overflow and shift UB, finite IEEE-754 `float`/`double`.
- Pointers, one-past-the-end arithmetic, local and multidimensional arrays, dynamic `new`/`delete`.
- Classes, constructors/destructors, RAII, temporaries, reference lifetime extension, inheritance, virtual dispatch.
- Object lifetime and reuse: scalar unions, placement `new`, nested member replacement, subobject phases.
- Exceptions, partial-construction rollback, stack unwinding, second-exception termination.
- Unspecified binary and call-argument evaluation order, plus two-thread message passing and mutex-guarded FIFO concurrency.
- Concrete template instantiations and named C++20 modules.

See [COVERAGE.md](COVERAGE.md) for the exact per-feature table and examples.

**Outside the guarantee:**

- **No machine-code verification:** Lean proves a theorem about the translated C++20 model, not the compiled x86-64 binary.
- **Trusted frontend:** Declaration selection and translating Clang’s AST into Lean are trusted ([docs/Frontend.md](docs/Frontend.md)).
- **Subset exclusions:** General multi-translation-unit linking, arbitrary standard library headers, external I/O, and indirect function pointers are excluded ([COVERAGE.md#exclusions](COVERAGE.md#exclusions)).
- **Search bounds:** The standalone interpreter runs one evaluation order by default; `--all` explores alternatives up to a budget. `unknown` and `not_refuted` are never proofs.
- **Specification review:** A verified proof establishes only the claim written in `Spec.lean`.

## Documentation

Start with [docs/README.md](docs/README.md) for the complete guided index.

| Guide | What it covers |
| --- | --- |
| [docs/Repairability.md](docs/Repairability.md) | Proving patch impossibility, mandatory edit sites, and minimum channel bits |
| [docs/InvariantDiscovery.md](docs/InvariantDiscovery.md) | Open-proof impossibility, read-cost lower bounds, and invariant learning |
| [docs/InvariantDiagnosis.md](docs/InvariantDiagnosis.md) | Refuting weak loop invariants in Lean while `App.result` is still open |
| [examples/interface/README.md](examples/interface/README.md) | UTF-8 argument-order bug and minimum-cost proof-rule repair |
| [docs/Terminal.md](docs/Terminal.md) | Using the `theseus` CLI on your own CMake project |
| [docs/Interpreter.md](docs/Interpreter.md) | Running the standalone C++20 interpreter (`--trace`, `--all`, `--allocations`) |
| [docs/Trust.md](docs/Trust.md) | Reviewing semantic contracts and independent `core/` replay (`theseus trust`) |
| [docs/Logic.md](docs/Logic.md) | Iris-Lean separation logic and all-order adequacy theorem |
| [COVERAGE.md](COVERAGE.md) | Supported C++20 constructs, examples, and exclusions |
| [DESIGN.md](DESIGN.md) | Semantic design decisions and proof boundary |
| [docs/Development.md](docs/Development.md) | Full builds, test suites, and dependency audits |

## Differential testing

The [differential test suite](fuzz/README.md) uses
[Ephyra](https://github.com/datadog-labs/ephyra) to generate C++ programs,
compare Theseus against native GCC and Clang runs on defined-behavior cases,
and shrink failing inputs. Minimized disagreements are tracked in
[DISAGREEMENTS.md](DISAGREEMENTS.md); proof experiments on generated callers
are recorded in [docs/Ephyra.md](docs/Ephyra.md).

## Use of AI in development

AI coding agents helped write parts of the implementation, Lean proofs, tests,
and documentation. A successful replay certifies the formal Lean statement as
written — always review `Spec.lean` and its assumptions when deciding whether
it captures the intended behavior.

## License

Theseus is licensed under [Apache 2.0](LICENSE). See
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) for bundled components.
