# Theseus

Theseus is a formal verification tool and C++20 operational semantics built in
Lean 4. It reads C++ functions directly from your CMake project using Clang 22,
translates them into an executable model in Lean 4, and lets you prove
properties for all inputs — or find concrete counterexamples when code fails
under an edge case or an unspecified C++20 evaluation order.

- **Website & interactive demos:** [akdemironur.github.io/theseus](https://akdemironur.github.io/theseus/)
- **Walkthrough 1 (edge-case bug):** [Dart VM `IsPowerOfTwo` walkthrough](docs/DartWalkthrough.md) ([browser version](https://akdemironur.github.io/theseus/dart/) · [starter project](site/dart.zip))
- **Walkthrough 2 (evaluation-order bug & proof rules):** [UTF-8 decoder demo](examples/interface/README.md) ([browser version](https://akdemironur.github.io/theseus/interface/))
- **Walkthrough 3 (loop invariants, discovery & agents):** [Loop invariant discovery & bounds](docs/InvariantDiscovery.md) ([browser demo](https://akdemironur.github.io/theseus/loops/) · [diagnosis guide](docs/InvariantDiagnosis.md))
- [Discover an invariant and prove which information it needs](docs/InvariantDiscovery.md)
- **Walkthrough 4 (repairing the Dart bug)** [Which function can fix it?](https://akdemironur.github.io/theseus/repair/) · [Run the example](examples/repairability/README.md) · [Read the command reference](docs/Repairability.md)
- **Documentation map:** [docs/README.md](docs/README.md)

## How it works

1. **Build your C++ project normally** with CMake and `-DCMAKE_EXPORT_COMPILE_COMMANDS=ON` using Clang 22.
2. **Import one C++ function:** `theseus inspect` and `theseus generate` resolve types, templates, and overloads through Clang and emit a Lean 4 model in `verification/<target>/Imported.lean`.
3. **Write a specification and probe it:** state the expected behavior in `Spec.lean`, lock the reviewed C++ and spec with `theseus lock`, and test concrete inputs or proof steps in `theseus session`.
4. **Verify and replay independently:** `theseus verify` and `theseus replay` re-translate the C++, check the proof, and replay compiled modules in `leanchecker`. Use `theseus trust` to confirm a public claim depends only on the standalone C++20 model (`core/`).

```bash
theseus init
theseus inspect --function 'dart::Utils::IsPowerOfTwo<unsigned int>(unsigned int)' --target power
theseus generate          # creates verification/power/{Imported,Spec,Proof}.lean
theseus lock              # pins the reviewed C++ source and Spec.lean
theseus verify --target power
theseus replay --target power
```

You can also run Theseus directly on a single `.cpp` file as an interpreter,
including `--all` to explore C++20 evaluation orders and `--trace` to inspect
step-by-step transitions. See [the interpreter guide](docs/Interpreter.md).

## Three concrete examples

### 1. Dart VM’s `IsPowerOfTwo` bug (all 2³² inputs)

In 2013, the Dart compiler used `(x & (x - 1)) == 0`, which returned `true`
for `0` (and its unit test expected `true` too), causing miscompiled code for
`x ? 0 : 0`. In the [Dart walkthrough](docs/DartWalkthrough.md), you import
Dart’s real pre-fix header into Theseus, expose `0` as a counterexample in an
interactive session, apply Dart’s one-line fix (`&& (x != 0)`), and prove the
fixed `unsigned int` instantiation matches the arithmetic definition of powers
of two for all 4,294,967,296 inputs.

### 2. A UTF-8 evaluation-order bug and proof-interface diagnosis

In `first(lead++, lead++)` ([`examples/interface/decoder.cpp`](examples/interface/decoder.cpp)),
evaluating arguments left-to-right rejects invalid UTF-8 (`224 128 128`), so a
single-order test passes. Evaluating right-to-left increments `lead` first and
accepts invalid UTF-8. Theseus finds and proves the 61-step failing execution,
then verifies the saved-variable fix across all 128 C++20 paths.

On the *fixed* C++ function, `scripts/theseus-interface` also shows how Theseus
diagnoses a stuck proof — separating a buggy C++ function from an overly narrow
proof interface and certifying the cheapest fix in Lean:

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

In one report, Theseus proves three things independently checked by `leanchecker`:
(1) the C++ code passes all 6 cases across all 128 orders (`App.result`),
(2) no proof exists while `lead` is hidden because `(237, 160)` and `(224, 191)`
conflict under every available rule (`App.missing`), and
(3) exposing just two 1-bit checks (`E0`, `ED`, cost 2) is the cheapest repair
(`App.optimal`). See [examples/interface/README.md](examples/interface/README.md).

### 3. Diagnosing a weak loop invariant before the C++ proof exists

For loops over arbitrary-length arrays like
[`count_equal`](examples/terminal/search/search.cpp#L15-L24), you cannot
pre-prove `App.result` before diagnosing a candidate invariant. Using
`cpp_check_invariant`, Theseus refutes weak loop invariants in Lean while
`App.result` is still open — without assuming or pre-proving that the C++
function is correct.

On `[7, 4, 7]` with `key = 7` (expected `2`):

| Candidate invariant | What Theseus proves (while `App.result` is open) |
| --- | --- |
| `count ≤ i ≤ size` | **Refuted (`exit`):** allows exiting at `i = 3` with `count = 0` (`App.boundsFail`). |
| Bounds + correct count at exit | **Refuted (`step`):** at `(i = 2, count = 0)`, reading the final `7` reaches `(i = 3, count = 1)`, exiting wrong (`App.exitOnlyFails.exclude`). Every valid invariant must accept `(2, 1)` and reject `(2, 0)`. |
| Bounds + `count == matches in data[0..i]` | `not_refuted` on the 10 probes (no theorem); universal proof then closes and replays `App.result`. |

Both refutations replay independently with `leanchecker` in an isolated
directory that contains neither `App.result` nor the repaired invariant. Stop
right at the second diagnosis with:

```bash
python3 examples/terminal/search/invariant/run.py --until exitOnly
```

See [docs/InvariantDiagnosis.md](docs/InvariantDiagnosis.md).

### Find an invariant for a loop that reads from both ends

The [two-ended counter](examples/terminal/search/discovery/ends/search.cpp)
consumes one end of an array per iteration. Given two inputs, Theseus
rules out every conjunction of comparisons between the count so far,
the final count and the number of matches still unread. It then tries
sums and finds `total = count + unread`.

```bash
python3 -B examples/terminal/search/discovery/run.py --target ends
```

The walkthrough checks that equation for every choice of endpoint in
the loop model. It replays the C++ proof twice, once with the learned
predicate and once with `cpp_readonly_prove` alone. See
[what the proof needs to know](docs/InvariantDiscovery.md).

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
- Unspecified binary and call-argument evaluation order, plus two-thread message passing.
- Concrete template instantiations and named C++20 modules.

See [COVERAGE.md](COVERAGE.md) for the exact per-feature table and examples.

**Outside the guarantee:**

- **No machine-code verification:** Lean proves a theorem about the translated C++20 model, not the compiled x86-64 binary.
- **Trusted frontend:** Declaration selection and translating Clang’s AST into Lean are trusted ([docs/Frontend.md](docs/Frontend.md)).
- **Subset exclusions:** General multi-translation-unit linking, arbitrary standard library headers, external I/O, and indirect function pointers are excluded ([COVERAGE.md#exclusions](COVERAGE.md#exclusions)).
- **Search bounds:** The standalone interpreter runs one evaluation order by default; `--all` explores alternatives up to a budget.
- **Specification review:** A verified proof establishes only the claim written in `Spec.lean`.

## Documentation

Start with [docs/README.md](docs/README.md) for the complete guided index.

| Guide | What it covers |
| --- | --- |
| [docs/DartWalkthrough.md](docs/DartWalkthrough.md) | Complete step-by-step walkthrough on Dart’s `IsPowerOfTwo` bug |
| [docs/Terminal.md](docs/Terminal.md) | Using the `theseus` CLI on your own CMake project |
| [docs/Interpreter.md](docs/Interpreter.md) | Running the standalone C++20 interpreter (`--trace`, `--all`, `--allocations`) |
| [docs/Trust.md](docs/Trust.md) | Reviewing semantic contracts and independent `core/` replay (`theseus trust`) |
| [docs/ProofInterfaces.md](docs/ProofInterfaces.md) | Diagnosing code bugs vs. insufficient proof rules (`scripts/theseus-interface`) |
| [docs/InvariantDiagnosis.md](docs/InvariantDiagnosis.md) | Refuting weak loop invariants in Lean while `App.result` is still open |
| [docs/InvariantDiscovery.md](docs/InvariantDiscovery.md) | Discovering formulas, proving observation requirements and replaying two-ended folds |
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
