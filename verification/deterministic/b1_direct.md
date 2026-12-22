# Supervising a single supplemental proof

[Direct observation](b1_direct.py) handles one serial `new/public-`
key, including the shared header check. It uses the same selection,
registry, tool and command checks as the [group reader](b1_public.md).
A successful result contributes one event to the [outer ledger](b1_barrier.md).
It grants no body or acceptance credit.

## Handoff

Use a trusted supervisor under `python3 -IB` at the reviewed checkout.
Supply separate external sibling directories `run` and `spool`. Reserve
`spool` for the supervisor, outside worker access and separate from the
edit comparison directory. Authenticate the options, barrier policy,
toolchain and records of the immediately required jobs independently.
For a proof consuming the partial list header the supervisor uses

```python
import b1_direct as direct
approval = release, snapshot, plan, review, REVIEW_PIN, run
reads = ["registry", "new/public-3-partial-source"]
prior = {k: dict(receipt=events[k]["receipt"], endNs=events[k]["endNs"]) for k in reads}
args = (approval, OWNER, options_file, OPTIONS_PIN, policy_file, POLICY_PIN,
        system, prior, spool)
descriptor = direct.prepare(*args)
# After independent review and serial admission of this descriptor
answer = direct.produce(*args, permit=APPROVED_HASH)
# In the reader, with pins retained outside the worker's output
checked = direct.check(*args, permit=APPROVED_HASH, observation=WAIT_PIN, receipt=RECEIPT_PIN)
events[OWNER] = checked["event"]
```

Other proofs and the header check read only `registry`. The request
includes the selected command, paths, input hashes, earliest launch,
resource limits and monitor version. The supervisor approves its
canonical digest, retains `answer["observation"]` and
`answer["event"]["receipt"]` independently and checks every job in
wave order. Supply the full receipt map to `b1_public.check` and all
events to `b1_barrier.check`. Each enforces constraints beyond this key.

## Observation limits

The [process monitor](warm/jobcost.py) starts a new session with null
input for this call. Its optional callback records the immediate child's
PID, group, session, executable, working directory, argv and environment
fingerprints from Linux `/proc` before reaping. Missing or inconsistent
observations fail. The monitor retains the `wait4` result, UTC, load,
monotonic bounds, split CPU time, peak KiB and both stream hashes.
The public receipt covers launch through wait. The ledger also charges
the surrounding monitor call. The index supplies nested elapsed time
and peak separately. Adding these figures to the outer charge would
double count work. Linux usage can include reaped descendants and the
inherited memory footprint. It cannot establish simultaneous group RSS.

Require a finite positive deadline. The watchdog rounds up to seconds.
Readback checks the exact nanosecond budget and peak. The supervisor
must enforce live limits, isolation, visibility and whole-job containment.
The nested driver can enter another process group. Killing only the
initial group at timeout leaves cleanup uncertain. Verify quiescence
before proceeding. Retain failures, including incomplete observations
after interruption. A stopped attempt cannot qualify or be retried here.

## Development checks

```sh
v=verification/deterministic
for name in direct public driver_tests resolver resolver_public
do
    python3 -IB -W error "$v/test_b1_$name.py" -v || exit 1
done
python3 -IB -W error "$v/warm/test_jobcost.py" -v
```

Nine direct tests cover admission, chronology, stream and usage
changes, missing proof and predecessor evidence, retained failures
and nested accounting. The public resolver fixture checks the selected
commands and source pins. A separate process-free exercise of the
installed code supplied a synthetic registry and four jobs with 19,
29 and 44 synthetic proof stages plus the header check. The group
reader and separate joint-proof readback agreed. The ledger reported
1,066 missing keys outside that five-record projection. Three small
Python children exercised the actual monitor with synthetic admission.
Only exit zero passed. Exit 7 and timeout retained failed records.
These tests leave live proof supervision and its isolation open.
