# Reopening a proper subproof in a changed parent

The [ordinal comparison](probes.md) leaves a local implication to
elaborate. This test supplies its actual proof as data. The surrounding
theorem still proves the current inputs match, applies
`Plan.Checked.exchange`, rebuilds the changed branch and proves the
original result. The independent observer remains in the same module.
See [what is revalidated](../pair/receipts.md).

## Focused use

Start with the [probes](probes.md), keeping `support`, `results`,
`tools`, `src` and the exported `LEAN_PATH`. Build
`Theseus.Framework.ProofData` and `Theseus.Framework.ProofRecall` in the
same project installation. Follow the [export instructions](../../../tests/framework/proofdata-export/README.md)
on the matching version-one editor sources. Use the resulting `out`
containing both DAG files as `nodes`. The prior objects must stay off
the consumer search path. Use new external absolute paths `reopened` and
`inspection` for the jobs and the independent Lean checks. Set `old`,
`live`, `fresh` and `codec` as in the export instructions.

```bash
set -eu
mkdir "$reopened" "$inspection"
original_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$reopened:$LEAN_PATH"
proof=tests/framework/proofdata
lake env lean -j1 -DElab.async=false -R "$src" -o "$reopened/MeasuredRecall.olean" "$src/MeasuredRecall.lean"
lake env lean -j1 -DElab.async=false -R "$proof" -o "$inspection/Controls.olean" "$proof/Controls.lean"
for case in Count Reset; do
  lake env python3 -I -B "$tools/reopen.py" "$case" "$nodes" "$reopened/$case-01"
done
export LEAN_PATH="$inspection:$reopened/Count-01:$reopened/Reset-01:$LEAN_PATH"
lake env lean -j1 -DElab.async=false -R "$proof" -o "$inspection/Retained.olean" "$proof/Retained.lean"
lake env leanchecker -v Theseus.Framework.ProofData Theseus.Framework.ProofRecall \
  Controls CommandCost Measured MeasuredRecall Retained
```

[ProofData](../../../Theseus/Framework/ProofData.lean) stores names,
levels and terms as flat JSON rows with backward references. It erases
metadata, preserves sharing and checks exact re-encoding. Bounds include
8 MiB, 131,072 rows, depth 1,536 and 64 universe arguments.
[Controls](../../../tests/framework/proofdata/Controls.lean) covers the
wire format, binding, closedness, stale claims and shared subgraphs.
[ProofRecall](../../../Theseus/Framework/ProofRecall.lean) reads a
regular file beside the consumer. It requires a closed lambda, a local
argument, a determined `Plan.Checked` target and checked immediate
constants. The kernel checks the application in the local context.
The candidate cannot install a declaration. Dependency closures and
allowed assumptions are checked separately. This procedure assumes
trusted project inputs and a fixed local installation.

## Read back the three variants

Use the absolute paths and original search path captured above. The
independent reader only reads files. It compares both original buffers,
the current support objects, the selected local values, the exact source
changes, the measured intervals and the consumer and replay records.
The additional Lean audit above checks the compiled values. Keep its
output separately.

```bash
set -eu
set -- "$results" "$reopened" "$old" "$codec" "$live" "$fresh" \
  --nodes "$nodes" --lean-path "$original_path"
python3 -I -B "$tools/retained.py" "$@" > "$inspection/comparison.json"
python3 -I -B "$tools/test_retained.py" "$@"
python3 -I -B "$tools/retained.py" "$@" --against "$inspection/comparison.json" > /dev/null
```

Use `--prefix` for a non-default Lean installation. The public form
takes the three installed tool objects as inputs. It reports no build
or wrapper timings for them. The development record also had separate
build and timing logs. The reader checks those records in its original
mode without `--nodes`. Both forms pin this specific proof vocabulary,
wire encoding and compiler. A changed proof requires another review.

## What was consumed

Each version-one object yielded just one eligible argument, at the
value of the first let under two lambdas. Only the outer argument was
captured. The current binding is under two additional local definitions.
[Retained](../../../tests/framework/proofdata/Retained.lean) reads the
compiled result and requires the exact decoded lambda applied to that
binder. It follows argument 8 (zero based) of `Checked.exchange` to
the returned value. Its controls substitute a beta-reduced value or
bypass the let while leaving it in the body. Each loses the required
provenance even though ordinary type checking can accept either form.

* `Count` carries the miss proof using comparison and cursor advance.
  The hit branch proves the changed assignment using the current target
  and read. The candidate has 620 rows and 10,048 bytes.
* `Reset` carries entry, body and teardown of the retained nested scope.
  The current proof checks destructor matching, the revised capture,
  destruction, assignment and new exit. Four original local arithmetic
  auxiliaries are inlined. One new auxiliary belongs to the edited
  branch. The candidate has 2,660 rows and 46,255 bytes.

The shared `Reuse` modules expose earlier parent facts. The closure audit
forbids depending on those parents and on the old branch rules. Neither
original `Receipt` parent module is imported. The negative consumer
checks an edited world in place of the original world, truncated data
and an invalid basename. Each consumer job checks both theorem types,
their assumptions and three module acknowledgements.

## Observations

The following raw heartbeats sum the parent and the observer. Reading
includes both the tape and proof. Validation includes checking the
candidate in context. Both are charged within elaboration. The final
declarations have separate kernel installation intervals.

| Case | Visits | Search | Read | Validation | Checking | Elaboration | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 0 | 0 | 32,258 | 1,092,709 | 1,602,379 | 12,712,783 | 14,315,162 |
| Reset | 0 | 0 | 131,771 | 1,765,042 | 1,513,284 | 7,593,497 | 9,106,781 |

Against ranked resolution, the two commands together avoided six and
two explicit visits and used 650,786 and 2,007,988 fewer elaboration
heartbeats. Against ordinal replay, elaboration fell by 677,870 and
2,036,020. Considering the changed parent alone, the latter reductions
are 677,786 and 2,036,044. The observer was elaborated in every arm.

These single observations exclude import, export, the separate occurrence
definition, the measurement module build and the subsequent audits.
The old object supplied only a source for extracting the local term.
The trials establish local consumption and [command costs](command-cost.md).
They cannot establish whole-module savings, a timing improvement or
a justification for enabling this path by default.
