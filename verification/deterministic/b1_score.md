# Before the selection job

[The adapter](b1_score.py) connects the reviewed B1 schedule to the first public
`finite-open` attempt. It binds one receipt to a subsequent command.
It cannot launch that command, select a case or establish outcome 6.

## Integration contract

Use an absolute external supervisor root and the same Python,
project, user and Lean installation throughout. Example interfaces for the
supervising driver follow. The two new jobs must occupy separate waves.

```sh
v=verification/deterministic
python3 -IB "$v/b1_score.py" jobs "$release" "$snapshot" "$scope" "$root" --pin "$scope_pin"
python3 -IB "$v/b1_score.py" check "$release" "$snapshot" "$plan" "$review" "$root" \
  --pin "$review_pin" --publication "$publication_pin" --first "$first_pin" \
  --observation "$score_receipt_pin"
```

1. Review both proposed jobs and the four earlier gates. In order, use output
   names `engine-freeze`, `contract-seal`, `client-seal`, `transfer-publication`,
   `automatic` and `public-score`. The first slot key is the public stack matrix
   key for the fifth directory. Its single command uses `run 12 finite-open`
   with external output `automatic/trial`. The second job runs
   `b1_score.py observe ROOT`. This untrusted proposal uses fixed paths so
   no reviewed argument needs the digest of a future receipt.
2. Finalize each predecessor receipt before its dependent stage. Assemble the
   three public events from the matching seals and set each event's `evidence`
   to that seal's raw receipt hash. Publish the prefix separately after the
   third seal. Preserve the third event's canonical digest as `publication_pin`
   before authorizing the attempt. The supervisor must validate publication,
   tool and build provenance, isolation and engine eligibility independently.
3. Capture the score command's `event.evidence` as `first_pin` and the raw
   score receipt digest as `score_receipt_pin`. Keep every pin independently
   through the check. A checked fourth event is suitable to append verbatim.
4. Pass the actual in-memory output of `check` to `require_dependency(binding,
   header)` immediately before any selection. The header fields are
   `command` from the reviewed selection job, `review`, the current `startNs`
   and `utcStartNs`, `prerequisite` equal to the canonical binding digest, and
   `previous` equal to the fourth event digest. Do not trust a submitted
   binding. The supervisor must enforce this check at the access boundary.

## Files

Every directory contains `stdout`, `stderr` and `receipt.json`. No other
entries are allowed in the score directory. The automatic job also has
exactly one `trial` directory. Its child times must fit the outer duration
when it succeeds. Every receipt
contains exactly `schema` equal to `theseus.b1-score/1`, `review` equal to the
B1 review pin, `command` equal to the canonical job digest, project `cwd`,
monotonic `startNs`, `endNs`, wall-clock `utcStartNs`, `utcEndNs`, integer
`exit`, raw stream digests `stdout` and `stderr`, plus the following fields.
Clock intervals use nanoseconds. Use SHA-256 over raw bytes for files and
`b1_coverage.key` for canonical objects.

| Job | Extra fields |
|---|---|
| Engine | `lock` hashes the Git lock review file `lock.json`. `commitment` hashes its `lock` object. |
| Three seals | `seal` contains precisely the event's `kind`, `previous` and `data`. Omit the future receipt hash. Store the published policy and three events in `transfer-publication/prefix.json`. |
| Automatic | `publication` is the third event digest. `manifest` and `index` hash the trial files, with null index on failure. `context` and `firstClose` hash the parsed manifest and event 1. |
| Public score | `before` maps each of the five earlier obligation keys to its `command`, `startNs`, `endNs`, `exit` and raw receipt `sha256`. |

The existing public reader authenticates the lock and reconstructs the
journal and any successful index. This reservation accepts one closed
`ok` or `failed` attempt. A failure remains a miss. An interruption requires
recovery in the development journal, which this single-command route cannot
represent. Preserve that evidence and stop here. A repair, extra trial,
unclosed record or changed publication fails this handoff.

## Limits

The check assumes an immutable, supervised filesystem, genuine command
observations and independently witnessed clocks. Credibility of seals and
the surrounding selection command still needs review. The public reader
uses local Git and toolchain queries in production. The adapter does not
attribute proof assistance, determine cleanliness, prove source freshness,
or authorize transfer credit. Its tests use invented reservations, report
and records with full project imports replaced and subprocesses blocked.
All 21 synthetic tests passed. Run them from the repository root with
`python3 -IB -W error verification/deterministic/test_b1_score.py -v`.
The [schedule test](test_b1_coverage.py) also exercises the real slot and
both command proposals with synthetic approvals.
