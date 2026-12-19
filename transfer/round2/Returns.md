# A method in an early return

Three [second-round](InitialResults.md) clients test an unfunded deposit
and return the current array value from the taken branch. The first two
reject a payment of nine. The third skips payment. The guard succeeded,
including the short-circuit case. The old [read rule](../../Theseus/Framework/Automatic/Early.lean)
required an unchanged store across the whole expression. The method needs
one fresh slot even though it preserves the abstract value. Its result
can only be used once that slot's cost and retirement are accounted for.
All three open proofs stopped at `Local`. All three controls also stopped
there before reaching the false equality.

The [return rule](../../Theseus/Framework/Automatic/Nested.lean) enters an
empty scope, checks lookup and validity there, applies the public
operation and transports ownership back through `jumpScope`. The
operation preserves the scope stack and must prove a `Patch`. Live
receiver storage excludes slot zero, so the patch preserves the empty
sentinel, unchanged outer resources and the allocation charge. The outer
cleanup receives the **updated** state and checks its remaining budget.
`earlyJump` skips any statement suffix. The ordinary continuation
condition excludes a change of dynamic dispatch phase. Methods returning
an integer by a direct call use this rule before the unchanged-store rule.

## Reductions

The [regression](paired_regression.py) replays all three originals first.
Typed reductions preserve declaration order, deposit history, condition
form and the promotional value `1 + value % 9`. Spelling goes to zero
and the payload to its least representative. The all-zero boundary
already has minimum size.

| PairedStream | Tuple | Site | Smaller tuple | Site | False claim |
|---|---|---|---|---|---|
| 27 | 1,1,2,4,24 | 12:60 | 1,1,2,4,0 | 9:58 | 5 = 6 |
| 28 | 1,1,0,12,26 | 12:36 | 1,1,0,3,0 | 9:33 | 4 = 5 |
| 30 | 0,0,0,0,0 | 8:33 | already minimal | | 1 = 2 |

Further deletions in C++ retain both receivers, their order, one
positive submission, the query and the returning branch at 6:28.
These 121-byte minima preserve the proof class and result. Their
allocation traces can differ. Dropping the submission changes the
answer to zero and removes the integer-operation dependency.
Each replay requires the original caller and control bytes, declaration
types, public import closure and audit. On a repaired engine the
control must reach exactly the false equality at the query site.

[Another caller](prior.py) uses the first-round RecordPair and Ticket
contracts. Two offers, 7 and 11, leave 7 in the previous slot. An
empty ticket selects that observation and skips a trailing return of 1.
The proof requires both `Run.innerCall` and `Table.Operation.returning`
by transitive dependency. Its control must leave `7 = 8` at 7:31.
These nine open callers test the rule. They supply no new linked
transfer credit.

## Replay

Use a fresh directory for each run. Set `attempt` to the preserved
second [initial attempt](FirstPass.md) directory. For the original
diagnostics set `THESEUS_PROJECT` to the absolute path of a built
checkout of `0b2d9377` and choose that build's CLI. For the repair
use the current checkout and add `--repaired` as below.

```bash
export LEAN_NUM_THREADS=1 THESEUS_PROJECT="$PWD" THESEUS="$PWD/.lake/build/bin/theseus"
out=$(mktemp -d)
python3 -B transfer/round2/test_paired_regression.py
for action in run check; do
  python3 -B transfer/round2/paired_regression.py "$action" "$attempt" "$out/pairs" --repaired
  python3 -B transfer/round2/prior.py "$action" "$out/prior" --repaired
done
```

The historical and repaired drivers require five groups per caller,
45 groups in all. They check returned diagnostics as well as exit codes.

Both development runs passed their respective checks on all 45 groups.
All nine callers changed from the scoped read obligation to a checked
open proof. All nine controls changed from the premature failure to
the specified false equality. Independent readers reconstructed each
run from the saved proof and kernel stages with subprocesses disabled.
