# Checking recorded Lean profiles

The [receipt reader](check.py) recovered the recorded heartbeat estimates
and all 238 self-time entries across 14 stages of the [six public
samples](receipts.md). The table gives sampled heartbeats per stage.
Only the guard examples have a separate caller adapter.

| Sample | Proof | Adapter | Link |
| --- | ---: | ---: | ---: |
| Calls 2 planned | 1956.099 | — | 523.989 |
| Live 2 planned | 2859.259 | — | 523.988 |
| Guards 1 planned | 1305.803 | 4022.506 | 145.000 |
| Guards 2 planned | 1849.033 | 4022.488 | 145.016 |
| Members 1 eager | 23365.107 | — | 1794.451 |
| Members 2 planned | 46952.459 | — | 2028.616 |

For `sampled_hb`, the reader decodes the hashed profile bytes and checks
the referenced columns, stack parents, indices and weights. It counts
each sample once if its stack includes a frame label starting with
`Elab.async` or `Elab.definition.value`. The sum divided by one million
uses the [project heartbeat units](../../../docs/Stress.md). The frontend
clock is excluded. This independent calculation follows
[`profile_units`](../../../scripts/framework_stress.py). The six receipts
all have positive samples. For `self_seconds`, the reader applies the
[pinned meter](../../../scripts/framework_measure.py) to the hashed log
and checks the entire map of rounded self times in seconds.

Use the original catalog, sample directory and support directory from
the [receipt instructions](receipts.md). For the two-guard sample run
from the repository root.

```sh
unset THESEUS_PROJECT
d=verification/deterministic/stress
python3 -IB -W error "$d/test_check.py" "$catalog" "$sample" branches 2 lazy --support "$support"
```

The [controls](test_check.py) passed 21 tests per sample. They alter each
profiled stage's totals in turn, double proof weights, add a log entry
and supply an invalid stack parent. Each mutation updates the relevant
digests and summary before checking rejection. These checks read existing
files and launch no proof jobs. They establish consistency with the supplied
traces and logs. They cannot authenticate a jointly fabricated record,
reconstruct unrecorded failures or compare paired arms.
