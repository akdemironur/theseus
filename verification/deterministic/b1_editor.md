# Two live edit sessions

[The controller](b1_editor.py) assigns one serial session to each
[public edit](editor/README.md). Each session opens a generated source
buffer and a receipt buffer. It replaces the text of each in place and
observes both versions after their diagnostic barriers. It records the
server and document identities, exact text and changes, diagnostics,
progress, hover and goal replies. A worker reconnect, stale position or
mismatched declaration invalidates the observation.

The generated document shows the changed translation. The receipt
document chooses between already compiled programs. Its resolution
does not depend on a live import of the first document. An independent
compiler and named replay check the current receipt parent on disk after
the session. Their search path excludes the editor workspace. The
parent and its observer are `Count.Replay.exchanged` and
`Observers.retainedA` for A, `OwnerReset.Replay.exchanged` and
`Observers.retainedB` for B.

## Development observation

The two sessions gave eight checked snapshots. All ten packet controls
per parent rejected their mutations. The independent compile and replay
steps passed for both parents. The table gives milliseconds for a
single observation. Buffer entries add the diagnostic wait and query
intervals. The session interval includes startup and both buffers.

| Case | Session | Generated v1 / v2 | Receipt v1 / v2 | Compile | Replay |
|---|---:|---:|---:|---:|---:|
| Count | 2,684.56 | 359.72 / 256.58 | 1,215.52 / 800.65 | 1,232.19 | 692.61 |
| Reset | 2,336.37 | 241.80 / 222.48 | 1,140.28 / 685.84 | 1,182.12 | 707.94 |

These observations used development objects and an inspected closure
of 1,199 files per session. An earlier attempt with a local virtual
address limit of 13,500,000 KiB failed while creating a server thread
on the first receipt. The two successful sessions used the default
address space and retained the 240 second command bound. The measurements
provide no estimate of proof reuse, work avoided or speedup.

## Reading a slot

Use `project` with the reviewed source map, slots and ordered routes.
Each full job includes 33 dependency commands, one session and two
independent parent commands. Run the descriptor in the specified
environment. The caller retains the successful stdout digest and passes
it to `checked_observation`. The reader checks the receipt and all raw
inputs, packet controls, resource intervals, command ordering and
inventory. It rejects attempted savings or acceptance credit.

For the five process-free scope, packet and charge controls, run
`python3 -IB -W error verification/deterministic/test_b1_editor.py -v`
at the repository root.
