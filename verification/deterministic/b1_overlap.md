# Supervising the A5 replay pilot

[The adapter](b1_overlap.py) binds the five ordered `overlap` keys and the
separate `a5-check` key. The existing [pilot](pilot/README.md) owns the
scheduler, case runner, resource sampling, recovery exercise, merge, probes
and independent journal check. Keep this pilot separate from shadow trials
and other timed work. No historical timing, published fixture path or
predecessor ledger is accepted.

## Supervisor API

Use the same absolute Python interpreter and home at planning and check time.
Retain the local public fixture commit, pinned package repositories, offline
Cargo cache and workstation tools required by the pilot. Its `generate`
command uses a private copy of the fixture revision defined in
[predecessor.py](../continuation/predecessor.py). The coordinator and
reviewed reader must match the B1 checkout. The benchmark measures that
scheduler on the fixed public payload. The trial does not measure building
B1 itself.

1. Get both jobs with `b1_overlap.jobs(root, src, fresh=True)`. Insert them in
   distinct driver waves in order, after driver tests. Their lanes are
   `A5` and `serial`. The check must finish before any other parallel wave,
   the shadow experiment or checkpoint 2. Neither is an additional job.
2. Authenticate the [coverage review](b1_coverage.md). Use
   `src, commands = b1_overlap.approved(release, snapshot, plan, review, pin, root)`.
   The reviewed argv anchors are the pilot run and independent check.
   The first job also owns the mandatory control and generation commands.
3. Call `produce(root, src, commands, pin, i, previous, invoke)` once per job
   in its assigned wave. Use `None` for the first predecessor. Independently
   seal its returned stamp and use that authenticated stamp for the second.
   The supervisor runs each exact `invoke(spec, stdout, stderr)` synchronously
   in the supplied `cwd` with the supplied environment and raw streams,
   returning the integer exit status. Keep the system monotonic clock,
   exclusive host access and original resource bounds. Preserve failures
   including partial streams, checkpoints and `failed.json`. Never resume or
   overwrite any trial. Prevent concurrent writes and changes to inputs.
4. Before releasing any subsequent work call
   `reviewed(release, snapshot, plan, review, pin, root, [first, second])`.
   It reconstructs both jobs from the approved plan and passes the full
   review ceiling to the lower-level reader. A ceiling above the measured
   full-sample limit fails, even if some waves leave workers idle.
   The supervisor enforces the returned cap. The records carry no
   acceptance or body credit.

## What gets checked

The first step requires all ten pilot controls, including wrong process
windows, pressure, missing cases, duplicates, changed definitions and
interruption. The existing pilot runs the unfiltered serial reference, then
1, 2, 4 and 6 workers only as permitted. Its disposable recovery exercise
retains the failed and retried attempts. A separate successful
`pilot/run.py check` is mandatory. It reconstructs the journals, full
case equivalence, tools, input seals, aggregation and recovery from the
original paths. The adapter binds both commands to the same sealed reports,
reference, pilot batches, recovery, stage probes and fresh aggregate.
The small reader alone cannot prove execution or host isolation.

The fixed scope is six launch cases, sixteen framework cases and combined
payment, 137 module arguments per kernel pass. The fresh pilot aggregate
covers the generated reports and one representative from an empty
environment. Neither the full acceptance aggregate nor individually
fresh replay follows from this.

The reader separately checks the first strictly positive overlap of actual
successful `leanchecker -v` children reported by the upstream observer.
It compares executable identity, isolation paths, command arguments,
acknowledgements, distinct worker and child PIDs, request digests and the
intersection from image observation through the last live poll. Wrapper
windows and launch requests count for nothing. The one permitted scalar
fallback pair can establish overlap without changing the scheduling ceiling.
Unmeasured arms stay stopped. The reported rates concern replay throughput.

In a separate parser check, the new reference and decision readers
processed the public development data from the [earlier pilot](pilot/README.md).
They recovered 23 cases, 137 module arguments, a ceiling of 1, a resource
pressure stop and an overlap of 7,103,453,042 ns in the fallback pair.
This exercises the raw child and reference formats. It supplies no
reviewed pilot receipts.

The 12 process-free tests use synthetic observations. Three of them bind
the actual matrix with a synthetic plan. They test the review ceiling,
a changed command in a resealed plan and stale reader bytes.

```sh
python3 -IB -W error verification/deterministic/test_b1_overlap.py
```
