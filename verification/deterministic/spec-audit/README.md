# Reading the specification panel

[check.py](check.py) inspects the saved outputs of the [offline
specification commands](../../../tests/framework/specification/README.md).
Supply the absolute directory printed by `replay.sh` and the specific
inspection directory printed by `check.sh`. From the repository root
use Python 3.11 or later.

```sh
tool=verification/deterministic/spec-audit
python3 -IB "$tool/check.py" "$root" "$inspection"
python3 -IB "$tool/test.py" "$root" "$inspection"
```

This read-only comparison runs no Lean, importer or C++ code. It checks
the exact public development panel. It reconstructs each canonical JSON
line from the pinned Lean commands and a separate test-to-status table.
It checks the selected location in each pinned translation, the C++
digests, the per-module logs, the ordered aggregate and the reviewed
`status.expected`. Each checked theorem must appear among the required
roots of that arm's audit payload. The reader independently reconstructs
the payload, imports, coverage notices, replay order and sorted inventory.

| Arm | Checked | Synthetic notices | Replay acknowledgements |
|---|---:|---:|---:|
| Original debit | 5 | 5 | 13 |
| Changed contract | 1 | 0 | 6 |
| Changed body | 1 | 0 | 5 |
| Equivalent observations | 2 | 0 | 8 |
| UniqueInt | 3 | 0 | 4 |

The weak debit contract permits two at five. The actual original
execution returns one. The changed contract rejects that result and the
changed body returns two under the original contract. The equivalent
case checks the named observations. Survival records a single input.
The ownership permission allows a modeled leak. The release witness
describes one execution. Five diagnostic notices carry no proof.

## Scope and optional records

The source and object digests each cover sorted lines of SHA-256,
two spaces, relative name and newline. The source group covers 32 files
including the two shell scripts, contract, role imports, dependency
audits, engine, native inputs and toolchain selection. The object group
covers 34 files under the common, arm and inspection directories. The
selected inspection is normalized to `inspection/`. A different object
encoding or changed panel requires review. Other inspection attempts
are listed separately and contribute no acknowledgement.

## Status constructors

The earlier command could label a diagnostic `contractCounterexample`
when given an opaque constant with that name in the `Notice` namespace.
The record still had `checked=false` and a null theorem. The
[command](../../../Theseus/Framework/SpecCheckMode.lean) now checks
the constructor list of the expected inductive type. The
[focused test](../../../tests/framework/specification/DebitTags.lean)
covers both channels separately from the panel. The independent reader
continues to check the expected strings against the source queries.

For the update we retained the four translations and four supporting
objects, then recompiled the 26 dependents against the revised command.
All 34 panel objects and 17 status records matched byte for byte.
The changed command module is outside the 34-object group. Its source
is part of the 32-file source inventory.

## Predicate and edge coverage

The [debit check](../../../tests/framework/specification/README.md#guard-evidence)
now includes a machine interpretation for every signed input and a
separate proof of absence on all paths of the concrete entry. An
incremental check used the reviewed four program objects and four
support objects. All 26 dependents were rebuilt. Seven object files
changed. The per-module reports and coverage notices stayed
identical. Named replay acknowledged all 36 entries. The reader checked
12 claims and five diagnostics, then rejected 22 in-memory mutations.
This comparison supplies no new archive receipts.

Where the development recorder's outer logs are available, append
`--archive "$command" "$pins" "$log" "$time"` to either command.
These are the recorded `command.json` beside the replay directory, the
inspection's SHA-256 inventory, its stdout and the GNU time report.
This mode checks the recorded process status, search path, source,
engine and executable hashes, entire native and query stdout, and the
inspection command and exit. It requires the original paths, toolchain
layout and binaries. The regular shell scripts alone do not capture
those outer records. The JSON field `commandReceipts` distinguishes the
two modes.

The reader checks saved evidence and role-specific artifacts. It cannot
establish process isolation or reconstruct proof terms from a log.
The Lean command checks an axiom allowlist before emitting each theorem
record. This panel emitted no separate `#print axioms` lines, so
`namedAxiomReports` is zero. The [controls](test.py) changed only bytes
in memory. The ordinary mode rejected 22 mutations and the recorded
mode rejected 24, including a failed command and an extra search path.
