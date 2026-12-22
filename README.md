# Theseus

Theseus interprets and verifies a subset of C++20 on x86-64 Linux (LP64).
You can select a function from a CMake build, state a contract in Lean 4
and prove it against the imported implementation.

Clang resolves types, overloads and conversions using the build’s compiler
flags. The Lean frontend translates the resulting syntax tree into a
[`Theseus.Program`](Theseus/Syntax.lean). The interpreter executes this
program one step at a time. The [proof rules](docs/Logic.md) let you reason
about those steps for a whole class of inputs.

## Verify a Boost.Spirit function

Catalog is a small CMake project that imports product codes from suppliers.
Its ASCII check accepts `BK-042`. Replace the digit `0` with byte `0x80`
and the check should fail. Catalog tests each byte with this static member
of Boost.Spirit’s `ascii` struct.

```cpp
static bool
strict_ischar(int ch)
{
    return ch >= 0 && ch <= 127;
}
```

The Lean specification requires a true result exactly when the input fits
in seven unsigned bits. The proof covers every signed 32-bit integer,
including negative values the byte loop never passes.

```lean
def sevenBit (ch : Int) : Bool := decide (0 ≤ ch ∧ ch < 2^7)
```

The [recorded Catalog session](https://akdemironur.github.io/theseus/catalog/)
shows the proof goals after each tactic, what breaks when `127` changes
to `128`, and how the original proof checks again after the repair.
The [project page](https://akdemironur.github.io/theseus/) compares the
three runs. To follow the session offline, open
[`site/catalog/index.html`](site/catalog/index.html) in a browser.

## Build the SDK

Use x86-64 Linux with Lean 4.37.1 (including Lake and `leanchecker`),
`clang++-22`, GNU coreutils and diffutils. The Catalog example also needs
Bash, CMake 3.20 or later, Ninja and `unzip`. Run the following commands
from the repository root. Lake uses the dependencies pinned in
[lake-manifest.json](lake-manifest.json).

```bash
lake build theseus Theseus.Framework Theseus.Framework.Inspect Theseus.Framework.VCMode \
  Theseus.Framework.ScalarInfer Theseus.Framework.MutableInfer Theseus.Framework.InvokePlan \
  Theseus.Framework.Discover Theseus.Framework.DiscoverFailure Theseus.Framework.UnaryCall \
  Theseus.Framework.Playback Theseus.Library.Execution Theseus.Library.Ring.Observers \
  Theseus.Library.Direct Theseus.Library.Unique.Target Theseus.Library.Dynamic.Rules \
  Theseus.Logic Theseus.Logic.Normal
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk"
export PATH="$sdk/bin:$PATH"
theseus doctor --json
```

Look for `"status":"ready"` and `"installed":true`. Keep this shell open.
Only build projects you trust. CMake builds and Lean metaprograms can
perform I/O.

## Run Catalog locally

The [example project](site/catalog/catalog.zip) includes the Boost 1.90
headers used by this build and the Lean source for the specification and
helper proofs. Unpack it into a fresh directory.

```bash
app=$(mktemp -d)
unzip -q site/catalog/catalog.zip -d "$app"
cd "$app"
```

The executable tests the two supplier codes. Theseus then reads
`build/compile_commands.json`, resolves the static member in `ascii.hpp`
and generates `verification/catalog/Imported.lean`, a source record and
two drafts. The commands below replace the drafts with the supplied
specification and a short proof that combines three results.

<!-- catalog-quickstart -->
```bash
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
./build/catalog
theseus doctor
theseus init
theseus inspect --function 'boost::spirit::char_encoding::ascii::strict_ischar(int)' --target catalog
theseus generate
cp proofs/{Spec,Provider,Properties}.lean verification/catalog/
cat > verification/catalog/Proof.lean <<'LEAN'
import Provider
import Properties

namespace App
theorem result : Claim program := by
  constructor
  · exact checked
  constructor
  · exact boundaries checked
  · exact highBytes checked
end App
LEAN
theseus lock
theseus check --changed
theseus verify --target catalog
theseus replay --target catalog --json
```

Look for `"status":"verified"` and `App.result : App.Claim App.program` in
the final response. Read these files under `verification/catalog/` to
see what the theorem means.

| File | Role |
| --- | --- |
| `Spec.lean` | Defines the required answer, the caller’s memory assumptions and the three parts of `Claim`. |
| `Provider.lean` | Proves `checked` by following the short circuit of `&&`, the parameter reads and the two comparisons in the imported code. |
| `Properties.lean` | Derives the answers at −1, 0, 127 and 128 and proves that the function rejects every byte from 128 through 255. |

`theseus lock` records the reviewed claim and source. `check --changed` can
reuse previous work. Both `verify` and `replay` rebuild the project proof
modules from source, audit the theorem and its dependencies, and invoke
`leanchecker` for independent kernel replay. For interactive work, use
[`theseus session`](docs/TerminalAPI.md) to inspect open goals, try tactics
and save a selected proof.

## Scope and limitations

- The Catalog theorem concerns a call to the imported Boost member. It
  assumes [valid caller memory](Theseus/Framework/UnaryCall.lean) with
  room for one parameter slot and proves that the call preserves the
  caller’s blocks. The C++ loop and executable have regression tests.
  The ASCII predicate accepts control codes, so it cannot enforce a
  complete product-code format.
- The Lean kernel checks a theorem about a [modeled program](DESIGN.md).
  The correspondence to C++ relies on the selected build configuration,
  Clang and the [translation](docs/Frontend.md). The proof makes no claim
  about the generated machine code.
- [Supported constructs](COVERAGE.md#supported-slices) vary by operation.
  General multi-unit linking, arbitrary library code, external I/O and
  indirect calls are among the [exclusions](COVERAGE.md#exclusions).
  An unsupported dependency can prevent verification even if the C++ builds.
- The [interpreter](docs/Interpreter.md) runs a single evaluation order by
  default. `--all` explores modeled alternatives within a budget. An
  incomplete search can miss outcomes, and a complete search covers only
  the choices represented by the model.

## Verify and reproduce

- [Use your own CMake project](docs/Terminal.md), [choose a build entry](docs/CompilationDatabase.md)
  and [select a declaration](docs/Selection.md).
- [Follow a source edit through a proof](docs/TerminalProof.md), [diagnose failures](docs/TerminalTroubleshooting.md)
  or [check a counterexample](docs/Playback.md).
- [Study the program logic](docs/Logic.md), [audit assumptions](docs/LogicAudit.md)
  and [trace library proofs to their callers](docs/LibraryVerification.md).
- [Run the development checks](docs/Development.md) or [inspect the terminal results](verification/terminal/results.md).

The [differential tests](fuzz/README.md) use [Ephyra](https://github.com/datadog-labs/ephyra)
to generate C++ programs and shrink failing inputs. For cases with defined
behavior, the harness checks Theseus and native runs under GCC and Clang
against the permitted outcomes for each case. See the
[minimized disagreements](DISAGREEMENTS.md) and the separate
[proof experiments with generated callers](docs/Ephyra.md).

## Use of AI in development

AI coding agents helped write the implementation, Lean proofs, tests and
documentation. A successful replay establishes the formal statement as
written. Review the specification and its assumptions when deciding whether
it captures the intended behavior.

## License

Theseus is licensed under [Apache 2.0](LICENSE). See the
[third-party notices](THIRD_PARTY_NOTICES.md) for bundled components.
