# B1 post-build registry

This gate compares the compiled registration and public surface report with
an independently reviewed expectation. It keeps three identities separate.

* Pin the exact bytes of [the Git plan](b1_snapshot.md), including its
  final newline. The verifier reconstructs that plan for the current HEAD.
* Pin the expected UTF-8 JSON from [framework_snapshot.py](../../scripts/framework_snapshot.py)
  on a separately reviewed public build. Use the unmodified, indented
  stdout with its final newline. Retain both pins together in the trusted
  external run manifest **before** the acceptance observation. No command
  here generates or updates the expectation.
* The actual stage records its checkout, machine, tool and object hashes,
  environment, command, monotonic interval, exit and raw output hashes.
  Preserve the receipt pin independently of the output directory.

## Command boundary

Use a committed, separately built checkout at its original location with
the pinned elan toolchain. Run the Git and pristine disk checks before
bootstrapping that build. At the post-build stage use absolute external
paths and a new `out` with an existing parent. The expected report must
already exist. Keep redirects outside `out`.

```sh
set -eu
gate=verification/deterministic/b1_registry.py
python3 -IB "$gate" run "$out" "$expected" \
  --plan-sha256 "$plan_pin" --expected-sha256 "$expected_pin" > "$stage_pin"
python3 -IB "$gate" check "$out" "$expected" \
  --plan-sha256 "$plan_pin" --expected-sha256 "$expected_pin" \
  --receipt-sha256 "$(cat "$stage_pin")"
```

Only `run` invokes the project query. It uses one Lean thread and
the original full report command. The reader requires the five source
groups reconstructed from Git, the original comparison limits, positive
counts, and exact labels, procedural sites and counts via the existing
snapshot validator. The legacy confirmation message cannot stand in for
the report. A successful stage has precisely `stdout`, empty `stderr`
and `receipt.json`. Both commands print the receipt SHA-256 on success.
Preserve incomplete and failed stages in the outer trial journal. Use
new paths for retries.

`check` obtains Git objects, reads the checkout and build and checks the
record without executing Lake, Lean or the query. Keep the project
object inventory stable through this check. The fingerprint covers
project library files with an `.olean` suffix component, IR, shared
objects and traces, plus the CLI, Lean, Lake and Python. The gate
rejects a project module with no tracked Lean source, library symlinks,
duplicate labels or sites, and source locations that disagree with
the procedure inventory reconstructed from the Git-pinned sources. It requires an object for each
direct framework and application module. It does not prove that the
objects came from the selected sources. Verify clean build provenance,
external dependencies, full kernel replay and trial chronology in the
supervising driver. This assumes trusted scripts, local tools, reviewed
expectations, reliable logs and exclusive access. It cannot authenticate
replacement of both evidence and trusted pins.

The source comparison at `0884271` matched all five groups against the
original file grouping function. Among 536 framework and application
modules, 91 contain 279 procedure sites. The eleven synthetic test
groups mock Git and the query process and use temporary files for the
project, tools, build and logs. Compiled registry agreement remains open.

```sh
python3 -IB -W error verification/deterministic/test_b1_registry.py -v
```
