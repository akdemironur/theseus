# Checking process order and outer costs

[The barrier reader](b1_barrier.py) reconstructs each command owner
from a [reviewed plan](b1_coverage.md). Each owner has one event even
when its result covers several keys. Use the [resolver](b1_resolver.md)
to establish command identity separately. The barrier checks the
reviewed schedule and process accounting. It never launches jobs or
accepts proof results.

## Authority

Call the reader in the supervised checkout.

```python
approved = b1_coverage.check(release, snapshot, plan, review, review_pin)
report = b1_barrier.check(approved, review, plan, policy, policy_pin, events, event_pin,
                          authorization=authorization, pilot=pilot)
```

Pass the live coverage result. Supply independent SHA-256 digests of
the exact policy and event file bytes. Approve policy before work and
obtain the final event digest from the supervisor after all attempts
close. The reader opens absolute paths relative to directory descriptors
on POSIX. It checks the size, unique regular file, digest and stable
inode metadata on the same read. JSON is parsed directly from those
bytes. Duplicate fields, nonfinite values, symbolic links and files
larger than 128 MiB fail. No path from a telemetry record is opened.

For the [edit comparisons](b1_edit.md), pass the live policy from
`b1_edit_review.prepare`. Include all 100 measurements, all twenty
joins immediately after them and the entire next wave. Each comparison
can read only its matching inputs. Ordinary warm slots may see the
baseline produced by the first arm in their group. The resulting
`editLedger` matches the event format of `b1_edit_review.supported`.
If exported, it still needs independent supervisor authentication.

For a full schedule or any member of a parallel wave, supply the live
result of [the pilot reader](b1_overlap.md). First obtain the pilot and
check stamps from a serial projection. Both receipts, arm keys, review,
revision and selected worker ceiling must agree with the wider schedule.

## Records

The executable [fixture](test_b1_barrier.py) gives exact field sets.

* The version 1 policy carries `schema`, `review`, `run` and `clock`
  identifiers, `mode` (`full` or `projection`), comparison
  `authorization` or null, and ordered `owners`. Each owner has its
  first key as `name`, approved `profile` and `visibility` digests,
  earlier owner names in `reads`, and nullable positive caps `maxWallNs`
  and `maxPeakKiB`.
* The log carries `schema`, `policy`, `run`, `clock`, enclosing `startNs`
  and `endNs`, `attemptsClosed` set to true and ordered `records`.
  Each row binds `owner` to the derived command, output, keys, scope,
  wave, revision and lane. Record observed profile and visibility,
  predecessor name and receipt pairs, receipt and stream digests,
  attempt, exit, process count, outer times, contained reader interval,
  CPU microseconds and peak KiB. An edit receipt hashes raw stdout.
  A comparison receipt hashes its report. Version 1 admits only a
  successful first attempt.
* The supervisor enforces host and file isolation, wall and memory
  bounds, clocks, complete process containment and the real access
  policy. It preserves evidence for stops and failures. Pinned data
  proves consistency with this supervisor's observations.

## Interrupted work and outer RSS stops

For explicitly approved independent leaves use policy and event
schemas `theseus.b1-barrier-policy/2` and `theseus.b1-barrier-events/2`.
The policy adds `recovery`, a map from eligible single-key owner to
maximum `attempts` and `retryKiB`. Other owners retain the first-attempt
format. The upper bound on a reservation increase follows the
[dispatch policy](../continuation/dispatch.py) of 12,288 MiB, or the
original reservation if larger.

For each recoverable owner supply `stops`, `final` and final `outerKiB`.
Each earlier stop has `record`, `status`, `outerKiB` and the digest of
the authenticated watchdog `evidence`. Retain its original nonzero exit,
interval, stream and receipt hashes and full costs. Only `interrupted`
and `rss` stops are supported. An increased reservation requires a
recorded RSS peak strictly above the preceding reservation. Interruption
alone leaves the reservation unchanged. Attempt numbers start at one,
with no gaps. The proof command, profile, access and input receipts stay
fixed. The final record must succeed. A proof failure, terminal stop or
incomplete attempt history blocks reduction. This reader requires the
supervisor to validate the watchdog evidence and attest a complete
history. Stop digests alone cannot establish why a process ended.

## Reading the costs

The output counts owners and keys once and charges every attempt.
It reports sums of outer time and CPU, wall-time union, durations by
number of simultaneously active owners, maximum concurrency and the
largest individual owner peak. A period with three active owners counts
once in `simultaneousNs` and twice in `extraConcurrentNs`. These are
outer process intervals. Evidence of kernel overlap requires the
independent pilot measurements. Never add scope unions, nested costs
or child clocks to the total. A projection lists missing keys. Time
outside its observed intervals may include omitted work.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_barrier.py" -v
python3 -IB -W error "$v/test_b1_barrier_review.py" -v
```

Ten synthetic tests cover identity, costs, profile changes, joins,
interruption and file capture. A separate integration test uses the
public matrix with invented commands, approvals and clocks. It selects
111 of 1,068 keys in 102 owners, then includes twenty comparison events.
The 957 omitted keys remain visible. The ten-key invocation costs one
interval. The independently read edit projection agrees on every event
and on the first start time of the following wave.
