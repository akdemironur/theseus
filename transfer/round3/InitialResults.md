# Third transfer on the frozen engine

All three implementations met the [first-attempt target](../../docs/FrameworkSnapshots.md#third-snapshot).
**39 of 39 clients closed automatically.** This includes all 30 single-library
cases and the nine combined applications. Each implementation had an
interactive proof, including its representation predicate and operation
laws. **Zero bodies earned automatic credit.** No second attempt was
needed on these sources. This was a [self-authored selection](README.md)
with knowledge of the previous examples.

The engine was frozen at `6b9d881`, the selection at `a157786` and the
[full proof plan](FirstPass.md) at `3b99766`. The indexed plan covered
39 distinct programs, 36 normalized shapes, 24 generated draws, eight
fixed generator boundaries and seven independent fixed applications.
A separate export of the plan commit matched the engine snapshot.
The proof and observation commands and both checks completed before
the first inspection. The [joined report](initial-results.json)
retains every source hash, outcome, obligation count and measured cost.

| Family | Cases | Shapes | Open caller | Linked automatic | Matched control | Proof seconds | Median per case | Maximum per case |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| PairFold | 10 | 9 | 10 | 10 | 10 | 788.17 | 78.34 | 85.68 |
| Gauge | 10 | 8 | 10 | 10 | 10 | 1,291.45 | 127.22 | 139.71 |
| Interlock | 10 | 10 | 10 | 10 | 10 | 1,140.82 | 111.14 | 127.42 |
| Channel aggregation | 9 | 9 | 9 | 9 | 9 | 1,471.65 | 160.23 | 181.75 |
| Total | 39 | 36 | 39 | 39 | 39 | 4,692.10 | | |

The 909 groups comprise 870 positive passes and 39 matched rejections.
Each case includes an open caller over public contracts, the source link,
a safety result derived from the all-choice proof, and an independent
execution witness. The control asks for a different result. Its failure
is a tactic check. The linked result and actual witness establish the
contradiction. All 429 separate observation stages passed, including 39
fixed results, 39 complete coalesced searches, 39 allocation histories
ending with no outstanding allocations and 156 native observations.
No new semantic disagreement arose.

## Cost and scope

| Provider | Claims | Files per claim | Tokens per claim | Tokens over claims |
|---|---:|---:|---:|---:|
| PairFold | 19 | 8 | 14,463 | 274,797 |
| Gauge | 10 | 17 | 26,254 | 262,540 |
| Interlock | 19 | 14 | 16,171 | 307,249 |

The two scalar owners reuse two files. Counting identical files once
gives 53,254 provider tokens. Per-application accounting gives 844,586,
including all 540 helper groups. The complete contract files cost
10,673 tokens over 48 uses. The 39 caller files cost 3,579 tokens,
including 2,820 for theorem statements and 156 for the identical
`by cpp_client` invocations. The report separates links, safety proofs,
witnesses and controls. It also records ten generator, oracle and plan
source files with 9,252 tokens.

The proof times sum measured commands. Caller groups took 343.80 seconds
in total, including 177.79 for proof compilation, 74.99 for audit and
91.02 for replay. Peak process memory in the proof run was 1,876,868
KiB. Each group used one Lean thread. Other development jobs ran
concurrently. Use the [clean serial procedure](../../docs/FrameworkAcceptance.md)
for timing comparisons.

These results apply to the three published interfaces under their
[resource and input bounds](README.md). They leave the two previous
first-pass records unchanged. The third plan reuses earlier proof
patterns and the fixed public API. New operations can still require
substantial manual proofs of memory, arithmetic and ownership facts.

## Check the report

Run the [input commands](README.md#reproduce-the-inputs) and
[proof and observation commands](FirstPass.md#execution) first.
Then use the report reader in the current project with the frozen
engine and original proof plan.

```bash
join=(python3 -B scripts/framework_transfer_report.py --version 3 "$work" "$work/combined.json"
      --compare "$v/initial-results.json")
"${join[@]}"
"${join[@]}" --check
python3 -B tests/framework_transfer_report.py
```

The comparison excludes machine-dependent timings, sizes and run hashes.
The local check recomputes those fields from the recorded evidence.
