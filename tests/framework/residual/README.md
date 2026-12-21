# Bounded control selection

[Residual.lean](../../../Theseus/Framework/Residual.lean) specializes a
list of up to eight statement queries. Each query requires a unique key,
the exact function index, a path from its body and the requested statement
form. Missing, ambiguous and unsupported sites fail the entire table.
The [elaborator](../../../Theseus/Framework/ResidualMode.lean) reduces a
closed table and emits its literal rows. A separate kernel equation in
[ResidualPrograms](ResidualPrograms.lean) checks each result.

| Public program | Fixed sites | Dynamic branch points |
| --- | --- | --- |
| `clear_all` | Loop at `[0]` and body block at `[0,1]` | Loop test |
| `IntQueue` | For both push and pop, branch at `[0,0]`, refusal block at `[0,0,1]`, skip at `[0,0,2]` and success return at `[0,3]` or `[0,4]` | Full and empty checks |

The direct interpreter repeats source selection and computes the actual
machine successors. The residual procedure indexes the emitted rows,
appends caller code and, where necessary, enters a scope. The soundness
theorem equates the complete successor lists even at an out-of-range index.
[ResidualOperations](ResidualOperations.lean) additionally proves a unique
source occurrence, an all-choice silent segment and a weakest-precondition
rule for every valid site. Memory, stack, caller code, history, assertions
and postconditions are universally quantified. [ResidualControls](ResidualControls.lean)
covers both Boolean outcomes at every test with a supplied all-choice
evaluation of its guard. It rejects the wrong statement form, a table over
budget and a same-length replacement that deletes the positive arm.
The latter changes the actual outgoing state for every caller.

These results cover control selection, one dispatch step and composition
with an evaluated guard. Guard evaluation, memory safety and the remaining
program are obligations for the consumer. Existing complete operation
proofs remain separate.

## Focused reproduction

Use the built public project with the pinned Lean toolchain, including
`Theseus.Framework.Revalidate`, `Theseus.Framework.Normalize` and
`Theseus.Library.Queue.Library`. Choose an absolute new directory `out`
outside the checkout. Use `input` for an existing trusted directory
containing the native `EraseInput.lean` and its checked `.olean`. Use
`audit` for the trusted object root containing `tests/framework/KernelDeps`,
`AuditModules` and `AuditParts`. Run these commands under Bash from the
project root.

```bash
set -eu
export LEAN_NUM_THREADS=1
.lake/build/bin/theseus import tests/framework/erase.cpp "$input/EraseInput.lean" --name InvokeCases.erase
mkdir "$out"
mkdir -p "$out/Theseus/Framework"
lib="$PWD/.lake/build/lib/lean/Theseus"
for child in "$lib"/*; do
  if [[ ${child##*/} != Framework ]]; then ln -s "$child" "$out/Theseus/"; fi
done
for dep in "$lib"/Framework/*.olean; do
  if [[ ${dep##*/} != Residual*.olean ]]; then ln -s "$dep" "$out/Theseus/Framework/"; fi
done
ln -s "$input/EraseInput.olean" "$out/"
ln -s "$audit/tests" "$out/tests"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for name in Residual ResidualMode; do
  mod="Theseus/Framework/$name"
  lean -j1 -R . -o "$out/$mod.olean" "$mod.lean"
done
dir=tests/framework/residual
for name in ResidualPrograms ResidualOperations ResidualControls ResidualAudit; do
  lean -j1 -R "$dir" -o "$out/$name.olean" "$dir/$name.lean"
done
leanchecker -v Theseus.Framework.Residual Theseus.Framework.ResidualMode \
  ResidualPrograms ResidualOperations ResidualControls ResidualAudit
```

## Development observations

The focused check used the existing public import and matched the native
source labels for erase and queue. The six modules elaborated and
replayed. [ResidualAudit](ResidualAudit.lean) checked 16 axiom reports
and the proof dependencies. The emitted data and its evaluator do not
depend on either source program, the selector or the direct interpreter.
The direct and shared proofs do not depend on generated rows.

| Module | Imported declaration occurrences in this module | Object bytes |
| --- | ---: | ---: |
| Residual | 137 | 901760 |
| ResidualMode | 2 | 175184 |
| ResidualPrograms | 8 | 254744 |
| ResidualOperations | 12 | 96368 |
| ResidualControls | 28 | 299704 |
| ResidualAudit | — | 2776 |

The direct and sharing wrappers visited 33 expression occurrences for
erase and 37 for queue. Neither wrapper contained a subexpression eligible
for this normalizer. These counts exclude their referenced theorem
bodies. The single development invocation for the two table specializations
and equations took 0.62 s including imports. All six modules replayed in
6.08 s together. There was no isolated import measurement, source-level
execution comparison, paired trial or speedup result. The existing default
is unchanged.
