# Four public inputs before scoring

[The controller](b1_seals.py) reserves four serial commands in the
[reviewed plan](b1_resolver.md). It uses the [Git lock](transfer/lock.md)
and the public prefix of the [selection protocol](transfer/selection.md).
The command inputs contain metadata only. The resolver reads neither a
future policy nor any selected source.

## Order and inputs

| Stage | Supervisor input on standard input | Checked output |
|---|---|---|
| engine-freeze | `document` from `commitment(plan, roles)` and the independently retained `commitment` digest | The Git-only revision, all 23 role hashes and the raw `lock.json` hash |
| contract-seal | `contracts` for the two families and the previously approved policy digest in `previous` | Both contract pins |
| client-seal | `previous` event digest, `author`, `contracts` and `allowed` | The public client script identity and the exact visibility commitment |
| transfer-publication | `previous` event digest and `policy` | Validated publication and three-event `prefix.json` |

Use compact sorted ASCII JSON terminated by one newline. The raw file
hash includes the newline. The event digest omits it. Each event adds
the raw receipt hash only after the corresponding command finishes.
The receipt can therefore be finalized without a circular hash.

The supervisor supplies a reviewed descriptor, review pin, independently
authenticated input, earlier checked verdicts in order, and the Git
revision to `produce`. Its callback receives the descriptor, input bytes
and exclusive output handles. It owns process isolation and limits.
Retain the returned stamp separately. A failed directory cannot be reused.
For independent inspection call `check` with the same inputs and that
stamp, rebuilding earlier verdicts in order. Carry the final publication
digest into the [first score check](b1_score.md). Authenticating the
original roster, policy approval, phase completion and clock observations
remains the supervisor's responsibility.

## Development checks

```sh
for suite in seals score resolver resolver_public
do
  python3 -IB -W error "verification/deterministic/test_b1_$suite.py" -v || exit 1
done
```

Nine handoff tests use a synthetic Git roster, fake invocation and
invented metadata. They pass the resulting files through the score input
reader and public policy checks. They also test reordered and overlapping
events, wrong visibility, changed contracts and client, invalid stamps,
changed files, malformed JSON and interrupted publication. These tests
establish no engine freeze, selection or transfer result.
