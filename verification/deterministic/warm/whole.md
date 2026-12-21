# Measure the commands around the two edited proofs

[Count and Reset](ranked.md) use the same opaque equality for the old
ranking. Each edit rebuilds a parent and an independent getter. The
earlier measurements cover these two proofs. This observation also charges
the selection data (`Observers.siteA` or `Observers.siteB`), its two proof
helpers and the setup, namespace and reporting commands. The site alone
requires three kernel additions. Counting only the two theorem commands
misses over a million elaboration heartbeats per file here.

## Reproduce a single development observation

Use the trusted local `ranked` directory from the [ranking comparison](ranked.md)
with the support, producer, library and edited artifacts intact. Set `work`
to a separate existing absolute directory outside the checkout. The two
output children must be new. Use the same absolute executable search path
for measurement and comparison.

```sh
set -eu
here=verification/deterministic/warm
python3 -IB "$here/whole.py" "$ranked" "$work/edited"
python3 -IB "$here/check_whole.py" "$ranked" "$work/edited" > "$work/measurement.json"
python3 -IB "$here/check_whole.py" "$ranked" "$work/edited" \
  --against "$work/measurement.json" > "$work/checked.json"
cmp "$work/measurement.json" "$work/checked.json"
python3 -IB "$here/compare_whole.py" run "$ranked" "$work/edited" "$work/objects" > "$work/bodies.json"
python3 -IB "$here/compare_whole.py" check "$ranked" "$work/edited" "$work/objects" > "$work/read.json"
cmp "$work/bodies.json" "$work/read.json"
python3 -IB "$here/test_whole.py" "$ranked" "$work/edited" "$work/objects"
```

[The producer](whole.py) runs one synchronous Lean worker. Each arm has
its own directory. Only the meter and the prepared dependencies are on
the proof search path. Each consumer receives the proposal bytes it
uses, with their digests in the source. The direct arm elaborates the
getter and the old local implication. The declaration arm reopens the
getter. The subproof arm also reopens the old local implication and its
choices. Each arm proves the changed sibling locally.

## One observation per file

All costs are raw Lean heartbeats. Search counts only explicit candidate
enumeration. Read and validation are included in elaboration. Adding
search, elaboration and declaration checking gives the measured total.
Gaps are the unassigned intervals between consecutive measured commands.

| File | Arm | Visits | Search | Read | Validation | Elaboration | Checking | Total | Gaps |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | Direct | 6 | 398,119 | 0 | 176,200 | 14,656,673 | 1,940,367 | 16,995,159 | 144,756 |
| Count | Declaration | 6 | 398,119 | 10,086 | 178,598 | 14,610,026 | 1,940,482 | 16,948,627 | 136,141 |
| Count | Subproof | 0 | 0 | 41,703 | 1,012,473 | 14,247,322 | 1,946,074 | 16,193,396 | 90,566 |
| Reset | Direct | 2 | 932,324 | 0 | 1,168,333 | 10,603,104 | 1,827,955 | 13,363,383 | 208,874 |
| Reset | Declaration | 2 | 932,324 | 11,774 | 1,170,954 | 10,553,667 | 1,828,067 | 13,314,058 | 199,467 |
| Reset | Subproof | 0 | 0 | 142,891 | 1,581,504 | 8,582,893 | 1,776,755 | 10,359,648 | 109,362 |

With getter reuse fixed, subproof reuse saved 362,704 elaboration
heartbeats for Count and 1,970,774 for Reset. Against direct elaboration
the differences were 409,351 and 2,020,211. Count's declaration checking
increased by 5,592 against the declaration arm. Its explicit validation
increased by 833,875. The measured improvement includes that validation.

## Checks and limits

[ModuleCost](../../../tests/framework/ranked/ModuleCost.lean) wraps the
remaining commands. It rejects unexpected declarations in setup and
reconciles every site constant with its kernel trace. The independent
[reader](check_whole.py) recovers the 16 and 17 command boundaries from
the instrumented files. It checks source byte ranges for the 14 and 15
additional commands, reuses the [proof interval reader](../choice/check.py),
and checks the diagnostics and disjointness through the last `end`. These
measurements include the wrapper's work inside its interval. They exclude
imports, parsing outside the intervals, serialization, support preparation,
audits and replay. Process elapsed times are separate. Any failed job
prevents a complete observation. There are no failed command or retry
credits in this sample.

The three arms have identical theorem statements. The audit checks
include getter links and rejection, consumption of the retained lambda
and use of the ranking equality. The 18 named replay acknowledgements
include the meter once and each arm's two modules plus its own audits.
The [object comparison](compare_whole.py) reads the two previously
available ranked arms and their metered counterparts in separate files.
[SamePayload](../../../tests/framework/ranked/SamePayload.lean) permits
one additional meter import. It compares the types and values of all 26
local declarations across the four pairs after stripping expression
metadata. It rejects a same-type identity application around a proof.
There is no prior ranked direct object for this comparison. The
[103 reader controls](test_whole.py) mutate records in memory.

This is a bounded command comparison with existing support and exports.
The two edits still need independent paired trials under matching Lake
conditions, full cost accounting and fresh judgments. This report grants
no acceptance or speedup claim.
