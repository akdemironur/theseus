# Verify a C++ function from the terminal

Start with an [installed Theseus SDK](#build-the-sdk-once) on x86-64 Linux,
Lean 4.37.1, Clang 22, CMake, Ninja, GNU coreutils and GNU diffutils. Add the
SDK's `bin` directory to `PATH`. Run the examples in Bash. Use trusted projects
because Lean metaprograms and project builds can perform I/O.

For a gentler first example on a single helper function, start with the
[Dart VM walkthrough](DartWalkthrough.md).

## How the CLI workflow fits together

Every verification project follows the same six steps from the root of a CMake
project that exports `compile_commands.json`:

| Command | What it does |
| --- | --- |
| `theseus init` | Initialize a Theseus verification workspace (`verification/`) in the project. |
| `theseus inspect --function … --target NAME` | Locate a C++ declaration (or template instantiation) via Clang 22 and record its build settings. |
| `theseus generate` | Emit `Imported.lean` (the C++ model), plus starter `Spec.lean` and `Proof.lean` files. |
| `theseus lock` | Hash and pin the reviewed C++ source and `Spec.lean` so later drift is detected. |
| `theseus session` | Open an interactive JSON-line session to test Lean tactics and probe concrete inputs. |
| `theseus verify` / `theseus replay` | Re-translate the C++, check the proof, and independently replay compiled modules in `leanchecker`. |

## Quickstart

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
