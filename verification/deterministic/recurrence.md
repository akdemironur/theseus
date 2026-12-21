# Source-bound scalar recurrences

[Recurrence](../../Theseus/Framework/Recurrence.lean) recognizes the
last two signed compound additions in a selected loop. It requires two
distinct targets, a read of the same counter and either a bare copy or
a literal multiple plus a literal. Reversing the statements changes
which value is read. The earlier body statements remain explicit
obligations. `Bound` fixes the imported definition, index and both
update positions. The diagnostic trace is separate from the proofs.

For a counter step `d` and a normalized update `y += a*x+b`, the
intercept includes `a*d` when the counter increments first. The proof
uses mathematical integers to establish

```text
x = x₀ + dk
2(y − y₀) = 2k(ax₀ + b) + adk(k − 1)
```

`Pair.preserve` proves the induction step, `Slots.execute` checks the
ordered source operations, and `Bound.apply` joins them at the selected
occurrence. Every executed product and addition has its own signed
range proof. The mathematical closed form is never evaluated by C++.

## Two full invocations

Both [source functions](../../tests/framework/synthesis/Recurrence.hpp)
use the importer with the original IntList node declaration. Their
[bindings](../../tests/framework/synthesis/RecurrenceCases.lean)
emit the following projections.

| Function | Definition and updates | Integer result | Exact spent slots |
| --- | --- | --- | ---: |
| `series` | 8, paths 2.1.0 and 2.1.1 | `3k² − 2k` with `k = (n+1) / 2` rounded down | 3 |
| `reverse_checksum` | 9, paths 3.1.4 and 3.1.5 | `n(n+1) / 2` for length `n` | `n+3` |

The [series call](../../tests/framework/synthesis/RecurrenceSeriesCall.lean)
covers natural inputs up to 50,000, requires a runtime store with at least
one slot, three available positions and an ordinary continuation. The
caller keeps an arbitrary resource and all earlier storage. The counter
uses stride two and the sum reads its previous value.

The [checksum call](../../tests/framework/synthesis/RecurrenceCall.lean)
takes a reference to the list's head member under its public live and
ownership conditions. The caller supplies an ordinary continuation,
length at most 65,535 and room for the exact bill. It gets the same node
identities in reverse order, the triangular sum and the arbitrary
caller frame. Each iteration retires its private node local. Pointer
manipulation, the earlier four statements, ownership and call setup
have explicit proofs. Rank and spent slots are separate fields.

The upper-bound counterexample at 65,536 is purely mathematical.
[Controls](../../tests/framework/synthesis/RecurrenceControls.lean)
also cover a stale stride, capture, repeated target, missing progress,
wrong statement order and overflow of an intermediate expression.
The chain checks include a stale generation and an extra terminal slot.

## Focused commands

Use the pinned native importer and existing project dependencies.
Choose an unused absolute directory `out`.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir -p "$out/objects/tests/framework" .lake/build/lib/lean/Theseus/Framework
export LEAN_PATH="$out/objects"
src=tests/framework/synthesis
source_file="$out/RecurrenceSource.lean"
import_recurrence() {
  .lake/build/bin/theseus import "$src/Recurrence.hpp" "$source_file" \
    --name Theseus.Tests.RecurrenceSource.program --library \
    --include examples/library --declarations "$@"
}
import_recurrence --write
import_recurrence
lake env lean -j1 -R "$out" -o "$out/objects/RecurrenceSource.olean" "$source_file"
lake env lean -j1 -R . -o .lake/build/lib/lean/Theseus/Framework/Recurrence.olean \
  Theseus/Framework/Recurrence.lean
lake env lean -j1 -R . -o "$out/objects/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
set -- RecurrenceCases RecurrenceControls RecurrenceSeries RecurrenceChecksum \
  RecurrenceFrame RecurrencePhysical RecurrenceLoop RecurrenceActivation \
  RecurrenceCall RecurrenceSeriesCall RecurrenceAudit
for m in "$@"
do
  lake env lean -j1 -R "$src" -o "$out/objects/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.Recurrence RecurrenceSource "$@"
```

[RecurrenceAudit](../../tests/framework/synthesis/RecurrenceAudit.lean)
checks four transitive conditions. Both whole calls must use the
recognizer and the typed step proofs. The development checks validated
two occurrence traces and 43 named reports. The one-thread module
checker acknowledged 13 modules in 11.09 s. These figures exclude
comparative measurement.
