# Public composition script for two contracts

The script fixes the client before selection. Its source is the three
public modules in the same directory as [PublicCalls.lean](../../../tests/framework/transfer/PublicCalls.lean).
From the repository root the following manifest digest is
`458857079bc06396e27ff8b1980b789a012b6913ea31447d4182a4a0690d6caf`.

```sh
dir=tests/framework/transfer
sha256sum "$dir/PublicCalls.lean" "$dir/PublicEntry.lean" "$dir/PublicTrace.lean" | sha256sum
```

[PublicCalls](../../../tests/framework/transfer/PublicCalls.lean)
consumes the inner operation of the first library and the outer
operation of the second. The common entry is a main function returning
`outer(inner(literal))`. Each signed integer operation can use local
owners. It must return normally, preserve earlier caller storage and
retire its own new slots. At the particular input it publishes an
integer, an exact additional slot count and an event word indexed by
the incoming block count. Both contracts quantify over caller stacks,
ordinary continuations, runtime stores with a nonempty block table
and sufficient room. The indexed rule preserves a disjoint frame.

[PublicEntry](../../../tests/framework/transfer/PublicEntry.lean)
requires the exact imported initial state, call and literal types and
the evaluation of the literal. The proof first uses the inner result
as the actual outer argument. Its resource premise includes block zero
and both bills. The outer history uses the intermediate block count.
[PublicTrace](../../../tests/framework/transfer/PublicTrace.lean)
proves the exact concatenated word and result of every terminating walk.
The public entry proof includes safety and progress on finite prefixes.
A concrete walk establishing existence is a separate obligation.

For a transfer application bind the names, literal, sites and public
results, prove the input shape and supply the room bound. Use
`PublicCalls.client entry one two room` unchanged. The entry evidence
must come from the actual new import. Each library must independently
prove its own contract and its own real operations, even if an operation
is exposed through a free-function wrapper. Charge those wrappers,
adapters and laws. No prior source or generated example may be counted
toward the transfer set. A digest alone cannot establish the chronology
or independence of a selection.

## Two operation keys

The [two nested callers](../../../tests/framework/transfer/composed/README.md)
reuse these three modules unchanged. A checked binder obtains the keys,
sites and literal from each native program. For `charge(series(3))` the
answer is 4. For `series(charge(3))` it is 0. Both links retire four slots.
Each query rejects the other order before using either provider. The
[context comparison](contexts.py) distinguishes five identical local
objects by their different imported programs. These public applications
precede selection.

## Public development check

The [component calibration](calibrate/README.md) exercises the open
query and the full provider, link, witness and audit graph. It records
the original rejected recurrence trace and the separate continuation.

[SeriesClient.cpp](../../../tests/framework/transfer/SeriesClient.cpp)
calls the existing `series` twice. The main expression maps 3 to 8 to
40. Both calls consume three slots and leave no new live blocks.
The [query](../../../tests/framework/transfer/SeriesQuery.lean)
discharges the shape and rejects literal 4 before either provider
proof is loaded. The [link](../../../tests/framework/transfer/SeriesInstalled.lean)
uses the public indexed series invocation under the newly linked
translation. The [execution](../../../tests/framework/transfer/SeriesRun.lean)
constructs an independent walk at fuel 768. The
[audit](../../../tests/framework/transfer/SeriesAudit.lean) establishes
both directions of the outcome and empty-history claim, excludes 8
as the final answer and checks declaration dependencies. This is one
known library. It earns no independent library or transfer credit.

Use the pinned installation with `Theseus.Framework.Recurrence` and
the imported library modules built. Let `deps` contain
`tests/framework/AuditModules.olean` and `KernelDeps.olean` in the
same module tree. Use an external absolute `out` for this example.
The module named `RecurrenceSource` here contains a main. Keep it
separate from the library-only version.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out"
src=tests/framework/transfer
for m in PublicCalls PublicEntry PublicTrace
do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
set -- .lake/build/bin/theseus import "$src/SeriesClient.cpp" "$out/RecurrenceSource.lean" \
  --name Theseus.Tests.RecurrenceSource.program --include tests/framework/synthesis \
  --include examples/library --declarations --link tests/framework/synthesis/Recurrence.hpp
"$@" --write
"$@"
lake env lean -j1 -R "$out" -o "$out/RecurrenceSource.olean" "$out/RecurrenceSource.lean"
lake env lean -j1 -R "$src" -o "$out/SeriesQuery.olean" "$src/SeriesQuery.lean"
lib=tests/framework/synthesis
for m in RecurrenceCases RecurrenceSeries RecurrenceActivation RecurrenceSeriesCall
do
  lake env lean -j1 -R "$lib" -o "$out/$m.olean" "$lib/$m.lean"
done
for m in SeriesInstalled SeriesRun
do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
export LEAN_PATH="$out:$deps"
lake env lean -j1 -R "$src" -o "$out/SeriesAudit.olean" "$src/SeriesAudit.lean"
lake env leanchecker -v PublicCalls PublicEntry PublicTrace RecurrenceSource SeriesQuery \
  RecurrenceCases RecurrenceSeries RecurrenceActivation RecurrenceSeriesCall \
  SeriesInstalled SeriesRun SeriesAudit
```

The public check yielded 16 named axiom reports under the three
permitted axioms, two recurrence descriptions and 12 module replay
acknowledgements.
