# Cumulative public checkpoints

The [controller](b1_checkpoint.py) derives four serial jobs from the
[reviewed schedule](b1_resolver.md). The [reader](b1_checkpoint_join.py)
checks each cumulative prefix. Checking the ten commands in a directory
alone cannot release the next wave.

| Through phase | Rows due | Slots including one preservation reference | Public slots |
|---|---:|---:|---:|
| 2 | 13 | 90 | 89 |
| 4 | 22 | 169 | 168 |
| 7 | 40 | 423 | 422 |
| 11 | 63 | 809 | 808 |

The table uses the original schedule without promotion. Each approved
comparison adds its paired slots when due. The current expansion must
retain all earlier observations, including stopped arms and conditional
arms that never started. New slots can occur between earlier ones.

## Commands and evidence

1. Use `jobs` for the public plan and `dispatch` after authenticating
   the build and phase prerequisites. Keep the pool idle. In the
   direct output directory write the returned `CheckpointRoots.lean`
   bytes. Give each child its own `tmp-N` and `regressions-N`.
2. The recipe expands the matrix, checks seven [companion groups](panel/README.md),
   elaborates an audit and replays that audit. Two scripts own seven
   declarations. The additional audit imports the defining modules for
   the other 29. Preserve both streams and all failures.
3. Seal `commands.json` as `b1_coverage.encode(rows)` plus a newline.
   Extend each exact descriptor by `stdoutSha256`, `stderrSha256`,
   `startNs`, `endNs`, `exit`, `userUs`, `systemUs` and `peakKiB`.
   Include `source` and `module` digests on the compilation row. The
   outer receipt hashes these bytes. Charge children inside the job.
4. Before any subsequent wave, check the [barrier](b1_barrier.md)
   projection from the start **through this job**. Match the same run,
   clock, review and all earlier stamps. Supply the pilot even for a
   serial continuation. Include all twenty [edit joins](b1_edit.md)
   and their following wave when applicable. The fourth checkpoint
   can itself be that wave.

## Trusted inputs

Pass the live schedule, resolver and barrier verdicts to `Context`.
For each due owner supply a `Checked` value in execution order. It
contains the actual reader identity, outer stamp, independently checked
result and one child per ordered key. Bind policy to the complete slot.
Give each child a path into that result and ordered control and replay
labels with their paths. A path consists of dictionary keys and list
indices. The adapter supplying paths must establish their meaning.
No submitted archive can supply its own trusted observations.

For a single slot in `b1_checkpoint_join.PROJECTION_PROTOCOLS`, use
`children=[projection_child(slot)]` with the live checked result. This
covers the named maps exported by [Adapter.check](b1_projection.py)
and [transport](b1_transport.py). The complete observation is at
`["observed"]`. Each control uses `["controls", label]` and each replay
uses `["endpoints", label]`, in slot order. A list of targets stays
intact. A single theorem may serve two roles under distinct paths.
The trusted reader still establishes the meaning of the returned maps.
Other result formats require their own projections.

Use the independent preservation reference and the immediately previous
checkpoint verdict. Supply the live edit review at phase 11. Each
phase-end supplement requires a separate approved policy and checked
records. `requests` derives their subjects, including affected groups,
panel cases, neighboring examples, proof and differential checks,
replay, required theorems and the shared dependency trial. The reader
rejects missing subjects, overlapping charges and unsupported omissions.
Forward the four vectors of 36 declarations to `b1_controls.require_companions`.

The [scaling handoff](b1_stress.md#checkpoint-handoff) carries measured
timeouts as stopped trials. Retain both the independent monitor's status
and the collector's exit. An incomplete series keeps its time charges
and outstanding roles at each subsequent checkpoint.

## Projection controls

From the project root, the following tests use public inputs and
synthetic observations. They launch no proof jobs.

```sh
for suite in projection_roles stress checkpoint complete driver_tests projection; do
  python3 -IB -W error "verification/deterministic/test_b1_${suite}.py" -v || exit 1
done
```

The [projection tests](test_b1_projection_roles.py) use the actual
resolver names and role maps of 38 readers over 244 base slots. They
compare both handoffs and reject a path to case metadata, a swapped
endpoint, a truncated list and a missing control. Their stamps and
observations are synthetic. The [scaling tests](test_b1_stress.py)
also exercise both handoffs on the complete 80-slot series and on
one-sided and two-sided proof timeouts. The [checkpoint test](test_b1_checkpoint.py)
uses four synthetic stops to check retention from phase 7 to phase 11.
Removing a single outstanding replay list breaks the carry check.

## Development evidence

```sh
for suite in checkpoint controls barrier resolver resolver_public
do
  python3 -IB -W error "verification/deterministic/test_b1_$suite.py" -v || exit 1
done
```

The checkpoint suite has eight tests. The synthetic four-stage example
includes 100 edit measurements and twenty joins. A public projection
checks all companion names and both promotion extremes. In a focused
development check all four matrix outputs matched byte for byte. The
generated module elaborated and passed named replay. Its 29 reports and
18 project imports matched. These results cover the adapter and the
audit module. Real phase-end evidence, reader-specific projections,
build provenance and the supervisor are still required.
