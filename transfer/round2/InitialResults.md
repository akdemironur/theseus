# Second selection on the frozen v2 engine

Only **one** implementation qualified on the first pass. All ten Deposit
callers closed and linked automatically, including two independently
written callers. The other implementations still had open work. Keep
these self-authored results separate from repairs. A further trial needs a
new freeze and a fresh selection in every category.

The [inputs](README.md) at `e860707` and the [complete initial plan](FirstPass.md)
at `c9072bc` preceded execution. The [v2 snapshot](../../docs/FrameworkSnapshots.md#second-snapshot)
matched before the first run. Both the proof and observation ledgers were
completed and checked before reviewing any diagnostics. The [joined report](initial-results.json)
retains each case, its group outcomes, source hash and measured costs.

| Family | Cases | Shapes | Open caller | Matched control | Linked automatic | Stage seconds | Median per case | Maximum per case |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| BandLatch | 10 | 10 | 10 | 10 | 0 | 628.16 | 63.31 | 70.32 |
| Echo | 10 | 10 | 10 | 10 | 0 | 807.51 | 79.25 | 89.12 |
| Deposit | 10 | 9 | 10 | 10 | 10 | 1,240.55 | 124.32 | 130.18 |
| Pricing | 9 | 7 | 6 | 6 | 0 | 1,269.18 | 142.11 | 150.13 |
| Total | 39 | 36 | 36 | 36 | 10 | 3,945.41 | | |

The 908 groups included 691 passes, 36 matched controls, 29 unclassified
failures, three unresolved obligations, three unexpected control outcomes
and 146 blocked groups. All 39 native imports and all 39 independent
execution witnesses passed. The separate observation ledger checked 39
fixed results, 39 complete coalesced searches, 39 allocation inventories
and 156 native observations on the four pinned compiler profiles. All
429 observation stages matched. There was no semantic disagreement.

## What stopped each proof

* The warnings-as-errors policy rejected `if_pos` and `if_neg` in
  [ArrayObserve](providers/array/ArrayObserve.lean) and
  [DynamicBranch](providers/dynamic/DynamicBranch.lean). The evaluator
  classified these as unclassified proof-stage failures. ArrayObserve
  occurred 19 times, including all nine Pricing programs. DynamicBranch
  occurred ten times. A total of 59 further helpers and 29 provider
  applications were blocked. The [Deposit provider](providers/lifetime/LifetimeBody.lean)
  passed all 19 applications, including the Pricing imports.
* PairedStream27, PairedStream28 and PairedStream30 stop at the
  `return chosen.current()` in a taken branch. The remaining goals are
  `Local` at lines 12, 12 and 8 respectively. The
  [nested return rule](../../Theseus/Framework/Automatic/Early.lean)
  requires evaluation in the entered scope with the same final memory.
  The query spends temporary slots. The three wrong-result controls
  stopped at the same premise before reaching the intended false equality.
  All three programs remain in the denominator.
* There were 29 blocked links and 29 blocked safety checks. Passing an
  open caller, one constituent implementation or a witness alone earns
  zero automatic credit.

The 39 invocations consumed 156 tokens in addition to 2,820 statement
tokens. The 35 byte-distinct provider files consumed 3,084 lines and
42,467 tokens. Their 587 physical copies cost 52,726 lines and 740,241
tokens. These are interactive implementations, including every supplied
helper. Automatic body credit is zero. The evaluator used one Lean worker,
25 million heartbeats per command and 240 seconds per stage. Other jobs
ran concurrently. Peak measured stage RSS was 1,867,552 KiB. Keep these
development times separate from final serial measurements.

## Reproduce

Use the revision containing this report and the frozen engine. Follow
the [input](README.md#reproduce-the-inputs) and [attempt](FirstPass.md#execution)
commands in order. Continue in the same shell. The report checks each
saved timing in its own ledger. Across runs it compares the scores, input
costs, shapes, failure stages, blocked groups and observations.

```sh
python3 -B tests/framework_transfer_report.py
python3 -B scripts/framework_transfer_report.py "$work" "$work/combined.json" --compare "$v/initial-results.json"
python3 -B scripts/framework_transfer_report.py "$work" "$work/combined.json" --check --compare "$v/initial-results.json"
```
