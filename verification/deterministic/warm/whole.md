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
## Does the counter change the proof?

The [object comparison](compare_whole.py) uses the two existing ranked
arms. For the direct arm it builds one module per edit without
`ModuleCost`, command wrappers or proposal files. Only the pinned
support directory is on the Lean search path during compilation.
All three comparisons retain `cost_theorem` for the two theorems.

[SamePayload](../../../tests/framework/ranked/SamePayload.lean)
permits one additional meter import. It checks the entire declaration
inventory, types, values, universe parameters, groups and definition
flags. The six pairs below agree after dropping expression metadata
alone. Binder names still participate. Wrapping the same proof in an
identity application fails the body check. Crossing the direct controls
with the declaration arm also fails, at `Observers.retainedA` and
`Observers.retainedB` respectively.

| Local declarations checked | Count | Reset |
|---|---:|---:|
| Direct | 5 | 10 |
| Declaration reuse | 5 | 10 |
| Subproof reuse | 5 | 6 |

The 41 occurrences include the sites and all local proof helpers.
The version two report also checks two separate **stock Lean** controls.
These replace both direct `cost_theorem` commands with `theorem`.
Strict equality fails in both files. After stripping macro scopes from
binder names alone in addition to expression metadata, all 15 direct
declarations agree. The reader requires the exact set of differences.

* Count changes two values, the parent and the getter.
* Reset changes the parent value plus the types and values of its
  helpers 1, 2, 3 and 5.

The additional check preserves binder base names and visibility, bound
variable indices, constant names and all applications. It never unfolds
terms or changes the result of a strict comparison. Both stock and direct
controls have the same search trace and allowed axiom lists. Their four
named kernel acknowledgements are separate from the original 18.

The two direct controls including replay took 4.92 seconds and the stock
controls took 3.62 seconds. The eight object comparisons took another
5.36 seconds. These are separate audit costs on one observation, outside
the heartbeat table. The [132 reader controls](test_whole.py) include
missing or crossed objects, replay counts and changes to the reported
scope differences. The version two reader requires process counters for
each new comparison job. Earlier four-pair records remain readable with
the earlier reader at `e60ff36`.

This is a bounded command comparison with existing support and exports.
The two edits still need independent paired trials under matching Lake
conditions, full cost accounting and fresh judgments. This report grants
no acceptance or speedup claim.
