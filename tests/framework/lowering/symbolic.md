# All initialized arguments of the selected loops

[The result theorems](SymbolicResults.lean) cover every signed input
for the two existing direct calls. At each exact step count the final
outcomes are specified separately for typed execution and imported
`Steps .all`. [The call proofs](SymbolicComplete.lean) also give
termination on both sides, prefix correspondence and an empty event
ledger. Both traverse indices 0, 2, 3, 4, 5. The loop skips 1.
Search returns the first match or 6. Accumulation stops at the first
running sum at least as large as the limit, or returns the last sum.

| Key | Result | Steps | Limit | Result | Steps |
|---|---:|---:|---|---:|---:|
| 0 | 0 | 64 | At most 0 | 0 | 74 |
| 2 | 2 | 144 | 1 to 2 | 2 | 160 |
| 3 | 3 | 188 | 3 to 5 | 5 | 210 |
| 4 | 4 | 232 | 6 to 9 | 9 | 260 |
| 5 | 5 | 276 | 10 to 14 | 14 | 310 |
| Any other | 6 | 282 | Above 14 | 14 | 318 |

Counts include invocation and the final machine step. The Lean
quantifier ranges over `Int`. Inputs outside the C++ range have only
a model interpretation. The [initial stores](Witness.lean) fix the
calling context. The evaluated reference denotes an initialized
`SearchKey` member. The value argument uses the empty caller store.
The uninitialized reference [fault](orders.md) remains separate.
The [trusted projection](README.md) and supported syntax are unchanged.

## How the proofs split

[BranchProfile](BranchProfile.lean) joins both operand orders at the
same instruction, stack and store. At a symbolic branch the proof first
checks the actual Boolean on the top of the stack. Its branch equality
permits specializing just that slot. The remaining transition budget
must cover each joined interval, including the selected exit.

[Search](FindSymbolic.lean) and [sum](SumSymbolic.lean) supply explicit
cost tables, interval lengths and conditions. The [macros](JoinChecks.lean)
apply the generic rules and check both orders. The [audit](SymbolicAudit.lean)
excludes the imported machine from the two body proofs and requires the
actual selection and both directions of transport in the invocation
results. It excludes earlier example results. [Controls](SymbolicControls.lean)
rule out an inverted condition, a return of 1 at key 1, and a common
step count for both exits with result 14.

## Focused check

The [order check](orders.md) now includes these eight modules. For an
isolated build of the extension use its directory `base` with
`base/objects`, the same project toolchain and a new absolute directory
`out`. The local copy keeps all test modules under one namespace root.
From the repository root use Bash.

~~~bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
mkdir "$out"
cp -a "$base/objects/tests" "$out/"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$base/objects:$(lake env printenv LEAN_PATH)"
export PATH="$(lean --print-prefix)/bin:$PATH"
names=()
for m in BranchProfile JoinChecks FindSymbolic SumSymbolic SymbolicComplete \
         SymbolicControls SymbolicResults SymbolicAudit; do
  f=tests/framework/lowering/$m
  lean -j1 -DElab.async=false -R . -o "$out/$f.olean" "$f.lean"
  names+=("tests.framework.lowering.$m")
done
leanchecker -v "${names[@]}"
~~~

These eight files cost 375 lines and 4,076 lexical tokens. Their objects
occupied 1,570,568 bytes. The new body modules elaborated in 9.41 and
11.73 seconds in one development observation. The eight named modules
replayed in 22.16 seconds. All 17 assumption reports used only standard
Lean assumptions. These times exclude preparation of the imported inputs.
