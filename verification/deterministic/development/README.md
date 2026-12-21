# Focused public development replay

Run from the repository root on Linux, with the selected Lean toolchain,
Clang 22, native importer and ordinary project dependencies already built
by Lake in this checkout. No older run directory or naming prefix is needed.
This command checks public development only. It gives no coverage of the
predecessor, clean acceptance, unseen transfer or paired measurements.

## Inspect and run

```bash
set -eu
dev=verification/deterministic/development
python3 -IB "$dev/test_driver.py" -v
python3 -IB "$dev/driver.py" plan
python3 -IB "$dev/driver.py" plan --details --fresh
parent=$(mktemp -d)
out="$parent/smoke"
python3 -IB "$dev/driver.py" run "$out" --suite smoke
python3 -IB "$dev/driver.py" check "$out" --suite smoke
```

The smoke suite is deliberately limited to the two tree model modules
and a separate native client translation with its independent witness.
`--case` selects one registered job and may be repeated. Use
`--suite panel` for all eight public cases in manifest order. Specify the
same selection at check time to require that denominator. With no selection,
`check` validates only the saved selection. Choose a new external path
for each new run. Use `resume "$out"` after interruption. It checks
completed cases before skipping them, retains prior attempts and starts
a new attempt for each unfinished case. A published index is immutable.
Changed sources, revisions, paths or existing artifacts require a new run.

The detailed plan includes exact command templates with placeholders for
the private attempt directory and pinned compiler paths. Every case performs
ordinary `leanchecker -v` replay of all modules it builds. `--fresh` on
`run` additionally requests a separate `leanchecker --fresh -v` for each
case root. Require `--fresh` on `check` when that evidence matters.
An ordinary replay never counts as a fresh one.

## Registered cases

| Case | Root | Generated modules |
| --- | --- | --- |
| views | ViewsAudit | none |
| mixed | MixedAudit | MixedSource, MixedHeader |
| recurrence | RecurrenceAudit | RecurrenceSource |
| invariant | InvariantAudit | RecurrenceSource |
| auxiliary | AuxiliaryAudit | RecurrenceSource |
| propagation | PropagationAudit | RecurrenceSource, StrideSource, Program for erase |
| tree | TreeAudit | TreeLibrary, TreeProgram, TreeShared |
| finite | StackAudit | StackProgram, StackHeader |

The source graph determines the order. The finite witness has no import
of the client or provider proof. The driver rejects plans that expose the
provider or its separately generated header before the open client. This
checks both the import graph and order. The Lean audit checks actual proof
dependencies.

## Evidence and boundaries

* `manifest.json` contains a content revision, ordered jobs, exact source
  files, project support objects, Lake traces, flags, compiler paths and
  binary hashes. The revision is a digest of selected inputs. It is not
  a Git commit. A supervising release driver must bind its own commit.
* The lock and append-only continuation journal protect one run.
  Each attempt under `jobs/` owns its translations, objects, environment,
  command records and logs. No case can load an old flat module called
  `Program` from another job. Registered framework modules and downstream
  consumers are rebuilt from source. Other project dependencies are staged
  privately and checked against their Lake source and binary traces.
* Native generation is followed by exact readback, declaration and ordered
  input checks. The Lean inventory reads direct imports and constant counts
  from each object. It separately resolves the root closure, checking module
  paths and recording external package artifact hashes. The checker rejects
  extra objects, changed proofs, missing acknowledgements and wrong command
  scopes. Module counts are separate from declaration-level audit coverage.
* `index.json` identifies every selected case, validated trial, replay scope,
  module argument, repeated module, command count, wall time and peak child
  RSS. Timings exclude coordinator work. Commands run serially with one Lean
  thread, 600 seconds and 6144 MiB RSS per child. This is a development
  policy, independent of any final measurement.
* The driver reuses `scripts/framework_replay.py`, `scripts/ReplayInventory.lean`
  and the continuation checkpoint library. The import scanner supports the
  project's current single literal import per line. The compiled graph is
  checked independently. An unsupported source form or changed registration
  is a reason to update the plan, never a reason to discard a case.
