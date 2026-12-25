# Theseus

Theseus interprets a subset of C++20 and checks proofs about C++ functions
in Lean 4. You choose a function from a CMake project and write a rule for
what it should do. Theseus uses the project's compiler settings and Clang
to resolve the code. It translates the function into a program that Lean
can run and reason about.

[Follow the example in your browser](https://akdemironur.github.io/theseus/)
or [download the CMake project](site/dart.zip).

To examine just the C++ model, run `(cd core && lake build)`. This builds
`Theseus.Behavior` from the same sources using the pinned Lean toolchain
and no external packages. See [the review procedure](docs/Trust.md) to
check a contract before loading any of its proof code.

## 1. Check Dart's power-of-two test

In 2013, Dart's compiler used this
[C++ helper](https://github.com/dart-lang/sdk/blob/eb5906ef0147badf04839f47343d4c82772882cc/runtime/platform/utils.h#L31-L34).
It returned `true` for zero. The original [unit test](https://github.com/dart-lang/sdk/blob/eb5906ef0147badf04839f47343d4c82772882cc/runtime/vm/utils_test.cc#L41-L46) expected `true` too.
[Dart's fix](https://github.com/dart-lang/sdk/commit/e174a4c18e170bd4b58e4894e14be493066a805c)
explains how this led the compiler to generate incorrect code for `x ? 0 : 0`.

```cpp
template<typename T>
static inline bool IsPowerOfTwo(T x) {
    return (x & (x - 1)) == 0;
}
```

**What should the function return?** For a 32-bit `unsigned int`, the answer
should be `true` exactly for 1, 2, 4, 8, and so on up to 2³¹. This rule is
the **specification** (or **spec**). We will write it in
[`verification/power/Spec.lean`](#3-write-the-specification), check why
zero fails, then prove the corrected function follows the same rule for
every 32-bit unsigned input.

## Build the SDK

Use x86-64 Linux, Lean 4.37.1 with Lake and `leanchecker`, `clang++-22`,
GNU coreutils and diffutils, Bash, CMake 3.18 or later, Ninja and `unzip`.
From the root of the Theseus repository, run the following commands.
Lake uses the versions in [lake-manifest.json](lake-manifest.json).
The default build includes the CLI and SDK. For the full set of research
proofs, translated programs and execution witnesses, run
`lake build theseus Theseus`. See [development checks](docs/Development.md).

<!-- dart:install -->
```bash
lake build
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk"
export PATH="$sdk/bin:$PATH"
theseus doctor --json
```

Look for `"status":"ready"` and `"installed":true`. Keep using this shell.
Only build projects you trust. CMake builds and Lean metaprograms can
perform I/O.

## 2. Build and import the original C++

The [starter project](examples/dart/) contains a short C++ program and
[five headers from Dart](examples/dart/SOURCES.md). Extract it into a new
directory so you can edit the header without changing the repository.

```bash
app=$(mktemp -d)
unzip -q site/dart.zip -d "$app"
cd "$app"
```

<!-- dart:build -->
```bash
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
./build/power
```

The first line is `0 -> true`. Subtracting one from unsigned zero wraps to
4,294,967,295. A bitwise AND with zero gives zero, so the comparison succeeds.

### Select the function

<!-- dart:select -->
```bash
theseus init
theseus inspect --function 'dart::Utils::IsPowerOfTwo<unsigned int>(unsigned int)' --target power
theseus generate
```

Theseus reads `build/compile_commands.json` and selects `platform/utils.h:32`.
The name `power` identifies this function in the project. Open
`verification/power/` in your editor. Run commands from the project root.

| File | What to do |
| --- | --- |
| `Imported.lean` and `source.json` | Theseus generated the C++ model and its source record. Leave both alone. |
| `Spec.lean` | Write your rule here. The generated `False` is a placeholder. |
| `Proof.lean` | Leave the draft in place for the session. You'll write the proof in step 5. |

## 3. Write the specification

Replace **all of `verification/power/Spec.lean`** with the following text.
The first definition, `expected`, is the rule. `List.range 32` lists
exponents 0 through 31. `any` asks if at least one power equals the input.

<!-- dart:spec -->
```lean
import Imported
import Theseus.Run
import Theseus.Framework.Inspect

open Theseus
namespace App

-- The result we want, independent of the C++ code.
def expected (x : Nat) : Bool :=
  (List.range 32).any fun k => x == 2 ^ k

-- Call the selected function with one argument in fresh memory.
def entry (x : Nat) : State :=
  .live [.invoke ⟨.bool, .prvalue, "IsPowerOfTwo"⟩ symbol [0]] [.num x] {}

def call (p : Program) (x : Nat) : Option Outcome :=
  run p 128 (entry x)

-- A fault, a timeout or an unexpected return cannot count as a match.
def observed (p : Program) (x : Nat) : Option Bool :=
  match call p x with
  | some (.normal 0) => some false
  | some (.normal 1) => some true
  | _ => none

def Claim (p : Program) : Prop :=
  ∀ x : Nat, x < 2^32 → observed p x = some (expected x)

end App
```

`observed` reads the answer from the Theseus interpreter. `some true` and
`some false` are normal answers. `none` means the call did not return a
Boolean within 128 steps. The last line of `Claim` says that for every
unsigned 32-bit input the call must return the answer you specified.

## 4. Check zero in a session

Save `Spec.lean`. Record the source and the rule you reviewed.

<!-- dart:lock -->
```bash
theseus lock
```

Start an interactive session.

<!-- dart:session -->
```bash
theseus session
```

Paste each line below into that session. Wait for a reply after each
line. These are JSON requests. The last one takes you back to the shell.

<!-- dart:questions -->
```jsonl
{"op":"state"}
{"op":"try","tactic":"intro x bound"}
{"op":"ask","question":"expected 0 = false"}
{"op":"ask","question":"observed program 0 = some true"}
{"op":"ask","question":"observed program 0 = some (expected 0)"}
{"op":"close"}
```

`state` shows what remains to prove. The `intro x bound` tactic introduces
an arbitrary input and its upper bound. `try` leaves your files unchanged.
Each `ask` starts from the saved draft.

| Question | Reply | Meaning |
| --- | --- | --- |
| `expected 0 = false` | `proved` | Zero is absent from the list of powers. |
| `observed program 0 = some true` | `proved` | The imported C++ function returns true. |
| Do the answers agree at zero? | `refuted` | Zero is a counterexample. |

## 5. Write the proof and see what remains

Replace **all of `verification/power/Proof.lean`** with the file below.
The proof treats zero separately. For positive inputs it shows that
`x & (x - 1)` clears the lowest set bit and that the result is zero exactly
when `x` is a power of two.

<details>
<summary>Show the complete Proof.lean file</summary>

<!-- dart:proof -->
```lean
import Spec

open Theseus
namespace App

-- Continue from the first branch or return with the result of the mask test.
private def afterMask (left : Bool) : Nat → State → Option Outcome
  | n + 1, .live (.choose i yes no :: k) _ m =>
    run program (n + 1) (.live (.choose i yes no :: k) [boolean left] m)
  | n + 1, .live (.jump .ret :: k) _ m =>
    run program (n + 1) (.live (.jump .ret :: k) [boolean left] m)
  | n + 1, s => (step program s).bind fun (_, t) => afterMask left n t
  | 0, _ => none

private def resume (x : Nat) (left : Bool) :=
  afterMask left 128 (entry x)

-- Theseus converts the operands and the result of & to unsigned 32-bit values.
private def mask (x : Nat) : Int :=
  let m : Int := 2^32
  let prev := ((x : Int) - 1) % m
  (↑(((x : Int) % m).toNat &&& (prev % m).toNat) : Int) % m

private theorem mask_eq (x : Nat) (bound : x < 2^32) (nz : x ≠ 0) :
    mask x = ↑(x &&& (x - 1)) := by
  have fits (n : Nat) (h : n < 2^32) : (n : Int) % 2^32 = n :=
    Int.emod_eq_of_lt (by omega) (by omega)
  unfold mask
  simp only [show (x : Int) - 1 = ↑(x - 1) by omega, fits x bound,
    fits (x - 1) (by omega), Int.toNat_natCast,
    fits (x &&& (x - 1)) (Nat.lt_of_le_of_lt Nat.and_le_left bound)]

-- The two revisions agree on every nonzero input.
theorem model (x : Nat) (bound : x < 2^32) (nz : x ≠ 0) :
    call program x = some (.normal
      (if (decide (x &&& (x - 1) = 0) && decide (x ≠ 0)) then 1 else 0)) := by
  have start : call program x = resume x (mask x == 0) := rfl
  have skip : resume x false = some (.normal 0) := rfl
  have accept : resume x true = some (.normal 1) := by
    -- Either return the test itself or evaluate the extra nonzero check.
    first
    | rfl
    | change some (Outcome.normal (if (x : Int) != 0 then 1 else 0)) = _
      simp [nz]
  rw [start, mask_eq x bound nz]
  by_cases h : (x &&& (x - 1)) = 0
  · simp [h, nz, accept]
  · have ne : ((↑(x &&& (x - 1)) : Int) == 0) = false := by simpa using h
    simp [h, ne, skip]

theorem matchesSpec (x : Nat) (bound : x < 2^32) :
    (decide (x &&& (x - 1) = 0) && decide (x ≠ 0)) = expected x := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, expected, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  rw [And.comm, Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound, rfl⟩
  · rintro ⟨k, _, hx⟩
    exact ⟨k, hx⟩

theorem result : Claim program := by
  intro x bound
  by_cases hz : x = 0
  · subst x
    try rfl
  · unfold observed
    rw [model x bound hz, matchesSpec x bound]
    cases expected x <;> rfl

end App
```

</details>

<!-- dart:before -->
```bash
theseus verify --target power
```

Expect `open` (exit 2). Lean has checked the nonzero case. The remaining
goal, marked by `⊢`, asks for agreement at zero.

```text
⊢ observed program 0 = some (expected 0)
```

An open goal alone means the proof is incomplete. The session established
that the two answers really differ.

## 6. Apply Dart's fix and check again

In `platform/utils.h`, replace the return statement on line 33 with
[Dart's corrected line](https://github.com/dart-lang/sdk/blob/e174a4c18e170bd4b58e4894e14be493066a805c/runtime/platform/utils.h#L33).
Leave both Lean files unchanged.

<!-- dart:fix -->
```cpp
    return ((x & (x - 1)) == 0) && (x != 0);
```

Rebuild and run the executable. The first line should now be `0 -> false`.
Refresh the imported function and review the new source record.

<!-- dart:refresh -->
```bash
cmake --build build
./build/power
theseus generate --apply
theseus lock --update-source
```

## 7. Verify and replay

Check the updated function against the specification you wrote in step 3.

<!-- dart:after -->
```bash
theseus verify --target power
theseus replay --target power
```

Both commands should report `verified` for `App.result : App.Claim App.program`.
They retranslate the source, rebuild and audit the proof, and use `leanchecker`
to check the compiled Lean modules independently.

For a public result stated directly over the C++ model, see
[semantic contracts and independent replay](docs/Trust.md). Use
`theseus trust` to require this stronger check. It reports statement
dependencies separately from the libraries used to prove the result.

## Scope and limitations

- The C++ executable prints seven examples. The proof covers all 4,294,967,296
  inputs to the imported `unsigned int` specialization in the Theseus model.
  It starts each call in fresh memory and requires a normal Boolean result
  within 128 interpreter steps. It makes no claim about other template
  arguments, the surrounding caller or the Dart compiler as a whole.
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
- [Replay a UTF-8 evaluation-order bug](examples/interface/README.md) and
  [synthesize a proof interface](docs/ProofInterfaces.md) for the repaired source.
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
