# Walkthrough: Dart VM’s `IsPowerOfTwo` bug

This walkthrough takes a real 2013 C++ bug from the Dart compiler, imports it
from a CMake project into Theseus, catches the bug at `0` in an interactive
session, applies Dart’s one-line fix, and proves in Lean 4 that the corrected
function is right for all 4,294,967,296 `unsigned int` inputs.

You can also [read the interactive version in your browser](https://akdemironur.github.io/theseus/dart/)
or download the starter project directly from [`site/dart.zip`](../site/dart.zip).

## 1. The bug

In 2013, Dart’s VM used this
[C++ helper](https://github.com/dart-lang/sdk/blob/eb5906ef0147badf04839f47343d4c82772882cc/runtime/platform/utils.h#L31-L34).
It returned `true` for zero, and its own
[unit test](https://github.com/dart-lang/sdk/blob/eb5906ef0147badf04839f47343d4c82772882cc/runtime/vm/utils_test.cc#L41-L46)
expected `true` too.
[Dart’s fix](https://github.com/dart-lang/sdk/commit/e174a4c18e170bd4b58e4894e14be493066a805c)
explains how this caused the compiler to generate wrong code for `x ? 0 : 0`.

```cpp
template<typename T>
static inline bool IsPowerOfTwo(T x) {
    return (x & (x - 1)) == 0;
}
```

For a 32-bit `unsigned int`, the function should return `true` only for
`1, 2, 4, 8, …, 2³¹` — never for `0`. We will express that rule as a Lean 4
specification, prove `0` fails on the original code, and prove Dart’s fix
passes for every 32-bit unsigned input.

## Prerequisites: build and install the SDK

Use x86-64 Linux, Lean 4.37.1 (with Lake and `leanchecker`), `clang++-22`,
CMake 3.18+, Ninja, Bash, GNU coreutils and diffutils, and `unzip`. Run these
commands from the root of the Theseus repository:

<!-- dart:install -->
```bash
lake build
sdk=$(mktemp -d)/sdk
.lake/build/bin/theseus install "$sdk"
export PATH="$sdk/bin:$PATH"
theseus doctor --json
```

Look for `"status":"ready"` and `"installed":true`, and keep using this shell.
Only build CMake or Lean projects you trust.

## 2. Build and import the C++ project

[`examples/dart/`](../examples/dart/) contains `main.cpp`, `CMakeLists.txt`,
and [five headers from Dart](../examples/dart/SOURCES.md), packaged as
[`site/dart.zip`](../site/dart.zip). Extract it to a fresh directory so you
can edit the header without modifying this repository:

```bash
app=$(mktemp -d)
unzip -q site/dart.zip -d "$app"
cd "$app"
```

Build and run the program normally:

<!-- dart:build -->
```bash
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
./build/power
```

The first line printed is `0 -> true`: unsigned `0 - 1` wraps to
`4,294,967,295`, and `0 & 4294967295 == 0`.

### Select the function in Theseus

Point Theseus at the `unsigned int` instantiation of `IsPowerOfTwo`:

<!-- dart:select -->
```bash
theseus init
theseus inspect --function 'dart::Utils::IsPowerOfTwo<unsigned int>(unsigned int)' --target power
theseus generate
```

Theseus reads `build/compile_commands.json`, finds `platform/utils.h:32`, and
creates `verification/power/`:

| File | Role |
| --- | --- |
| `Imported.lean` and `source.json` | Generated Lean model of the C++ function and its build record. Managed by Theseus. |
| `Spec.lean` | Your specification. Starts with a placeholder `False`. |
| `Proof.lean` | Your proof. Starts with `cpp_inspect` so you can probe goals interactively. |

## 3. Write the specification

Replace **all of `verification/power/Spec.lean`** with the file below.
`expected` defines powers of two using plain arithmetic (`List.range 32` tests
exponents 0..31). `observed` runs the imported C++ model for up to 128 steps
in fresh memory and rejects faults or timeouts (`none`). `Claim` states they
agree for all `x < 2^32`.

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

## 4. Expose zero in an interactive session

Save `Spec.lean`, lock the reviewed source and specification, and open a
session:

<!-- dart:lock -->
```bash
theseus lock
```

<!-- dart:session -->
```bash
theseus session
```

Paste one JSON request per line (the last line returns you to the shell):

<!-- dart:questions -->
```jsonl
{"op":"state"}
{"op":"try","tactic":"intro x bound"}
{"op":"ask","question":"expected 0 = false"}
{"op":"ask","question":"observed program 0 = some true"}
{"op":"ask","question":"observed program 0 = some (expected 0)"}
{"op":"close"}
```

| Question | Reply | Meaning |
| --- | --- | --- |
| `expected 0 = false` | `proved` | Zero is not in `2^0 .. 2^31`. |
| `observed program 0 = some true` | `proved` | The imported C++ returns `true` for `0`. |
| `observed program 0 = some (expected 0)` | `refuted` | Zero is a proven counterexample. |

## 5. Prove all positive inputs and isolate zero

Replace **all of `verification/power/Proof.lean`** with the file below.
It has three parts: `model` steps the interpreter through the unsigned 32-bit
bit operations for nonzero `x`, `matchesSpec` connects `(x & (x - 1)) == 0 && x != 0`
to `expected x`, and `result` splits `x = 0` from `x ≠ 0`.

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

Run `verify` on the original code:

<!-- dart:before -->
```bash
theseus verify --target power
```

Expect `open` (exit code 2). Every positive input is already proved; only `0`
remains:

```text
⊢ observed program 0 = some (expected 0)
```

## 6. Apply Dart’s fix and refresh the import

In `platform/utils.h`, replace line 33 with
[Dart’s corrected return statement](https://github.com/dart-lang/sdk/blob/e174a4c18e170bd4b58e4894e14be493066a805c/runtime/platform/utils.h#L33).
Leave `Spec.lean` and `Proof.lean` unchanged.

<!-- dart:fix -->
```cpp
    return ((x & (x - 1)) == 0) && (x != 0);
```

Rebuild, re-import the function, and update the source lock:

<!-- dart:refresh -->
```bash
cmake --build build
./build/power
theseus generate --apply
theseus lock --update-source
```

The first line printed by `./build/power` changes to `0 -> false`.

## 7. Verify and replay

<!-- dart:after -->
```bash
theseus verify --target power
theseus replay --target power
```

Both commands report `verified` for `App.result : App.Claim App.program`. They
re-translate the current C++ source, rebuild and audit the proof, and replay
the compiled Lean modules independently with `leanchecker`.

## Scope of this proof

- **Proved:** All 4,294,967,296 `unsigned int` inputs to the imported
  `IsPowerOfTwo<unsigned int>` specialization return the required Boolean
  within 128 interpreter steps starting from fresh memory.
- **Not proved:** Other template instantiations, callers outside this function,
  the Clang-to-Lean translation itself, or the compiled machine code. For
  public contracts stated directly over the standalone C++20 model, see
  [Trust.md](Trust.md).
