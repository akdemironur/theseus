# Binding the ordered workflow to the B1 plan

The adapter proposes one job before approval and checks observations after
execution. The supervising driver owns all launches and independent pins.
The adapter cannot start a workflow. Its verdict always carries
`acceptance=false` and `newBodyCredits=0`.

Run from the project root. Use the same absolute Python interpreter, Linux user, toolchain
and project root for proposal and checking. Use an absolute external `root`
for the driver's output tree. Keep the two review pins and the receipt pin
in trusted storage separate from the submission.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_workflow.py"
python3 -IB "$v/b1_workflow.py" job "$release" "$snapshot" "$scope" "$root" --pin "$scope_pin"
python3 -IB "$v/b1_workflow.py" check "$release" "$snapshot" "$plan" "$review" "$root" \
    --pin "$review_pin" --observation "$receipt_pin"
```

The first command uses only synthetic fixtures. The second consumes the
ordinary B1 scope and emits the job object for insertion into the plan.
Its two ordered keys identify transport-edit and clean-reconstruction. Reserve
the job after the current build, registry and every packages trial. Use
the registry argv from `b1_registry.md` with the absolute interpreter and the
relative script path as printed there. Retain each prerequisite's
`receipt.json` directly under its reviewed output name.

## Supervisor record

Create `root/workflow` exclusively for this job. Execute the exact proposed
command with the exact environment from the reviewed job and working directory
at the repository root. The workflow creates `trial` below that folder.
Preserve raw `stdout` and `stderr` there. The fourth entry is `receipt.json`.
The separately authenticated SHA-256 of its raw bytes is the observation pin.
All intervals use the same system monotonic clock in nanoseconds. Each
`command` is `b1_coverage.key(job)` for the complete approved job.

| Field | Required value |
|---|---|
| schema | `theseus.b1-workflow/1` |
| review, command, cwd | Review pin, job digest and absolute repository root |
| startNs, endNs, exit | Controller interval containing every inner stage and numeric zero exit |
| stdout, stderr | SHA-256 of each outer stream |
| manifest, index | SHA-256 of the raw workflow `trial/manifest.json` and `trial/index.json` |
| before | Object keyed by `legacy/current-build`, `registry` and each packages slot key |

Every `before` value has exactly `command`, `startNs`, `endNs`, `exit` and
`sha256` for the corresponding command, successful interval and child
receipt digest. The supervisor must validate the build and package receipts
before publishing this record. The adapter reopens each prerequisite
through its [dedicated checker](b1_installations.md). The registry is
bound to the snapshot and reviewed expectation. Both package arms must
agree on the checked claims and selected results of every installation.

The third command reconstructs coverage and the local workflow, takes the
workflow lock and checks the retained stages through `workflow.verify`.
This uses local Git inspection and seven locally derived Python data readers.
It never starts a package producer, proof or replay. The reconstruction arm
owns the independent rebuild. The incompatible supply and all seven readers
are shared. The two arms account for a single controller execution. Inspect
the underlying stage records for costs and controls.

## Synthetic checks

The 17 tests use the public matrix, the invented coverage plan fixture,
the real command builder and the package report cross-check. They block
subprocesses and mock Git context, registry execution checks and the inner
workflow verifier. Moving the registry behind its consumer, altering the manifest
or the index with newly computed hashes, following an indirect path and
replacing the receipt during inspection all fail. No live evidence is established.
The four real source kits and installation boundaries are checked without
compiling. Build provenance, isolation, live comparison and a full independent
delivery verdict still require the supervising driver.
