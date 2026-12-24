# Cost of the three local projections

The [versioned record](../../../../Theseus/Framework/Dependencies.lean)
shares B's destructor read between transport and edited reset. Its
source cost depends strongly on how much prior work is charged. Keep
the specialized defaults. A [separate command comparison](commands.md) prices
one binding, its two uses and both invalidations at five equal statements.

## Reproduce the static comparison

From the repository root, use Python 3.10 or later and a new report path.

```sh
d=verification/deterministic/pair/shared-cost
python3 -IB -W error "$d/test.py" -v
python3 -IB -W error "$d/check.py" > "$report"
python3 -IB -W error "$d/check.py" --against "$report" > /dev/null
```

The reader uses the [matrix](../../matrix/plan.json) rows
`record-loop`, `record-map`, `record-reuse` and `record-change`.
It checks [input pins](inputs.sha256), the theorem pairs in
[SharedAudit](../../../../tests/framework/edits/SharedAudit.lean)
and the named consumer edges in
[SharedIdentityAudit](../../../../tests/framework/edits/SharedIdentityAudit.lean).
It counts source and checks shapes at pinned locations. The original
Lean audits establish equality of statements, argument identity and
dependency exclusions. Their commands are in [shared](../shared.md)
and [identity](../identity.md). No Lean job runs here.

## Local source at eight equal statements

Numbers are lexical tokens from [framework_measure.py](../../../../scripts/framework_measure.py).
Each build column includes local fact producers, preparation and gathering
prior results. Use starts at projection, reconstruction or application
of those results. Statements and inline negative tests are separate.
The imported column shows an optional additional charge for selected
prerequisites, specialized then shared.

| Root in the shared arm | Specialized build | Use | Shared build | Use | Imported | Premises still supplied in either arm |
|---|---:|---:|---:|---:|---:|---|
| sharedHit | 26 | 16 | 93 | 57 | 323 / 0 | Operation laws, link, live input |
| sharedRemoval | 14 | 40 | 18 | 40 | 0 / 0 | Link, phase, advance edge |
| sharedWalk | 24 | 180 | 229 | 184 | 302 / 0 | None beyond parameters for this witness |
| mappedA | 29 | 12 | 143 | 12 | 162 / 144 | Support, range, ordinary continuation, room |
| mappedB | 29 | 9 | 145 | 9 | 105 / 73 | Support, room |
| A.missCase | 175 | 31 | 290 | 26 | 0 / 0 | Ready |
| B.dispatch | 30 | 59 | 193 | 83 | 190 / 73 | None beyond machine and argument parameters |
| B.teardown | 7 | 16 | 591 | 85 | 1089 / 73 | Input support |

The 14 premise groups count explicit bundles once each. Their internal
laws, assumptions inside the result and data parameters are outside
this count. No dynamic unfinished-goal trace was recorded. The
specialized miss supplies its current match inline at reconstruction,
so the use column includes that argument. The hit computes its final
fee after building the stop. Both partial walks test the wrong deletion
inside the theorem. Each such control occupies 17 tokens.

[sites.json](sites.json) lists application, compared names, premise
groups and two selections per row. A selection gives the module stem,
first line, last statement line, last preparation line, final line,
local helper ranges and selected prerequisite ranges. Ranges include
both endpoints. Unions deduplicate by file and physical line. Statement
totals include the binders as written on each theorem. The specialized
map puts some binders in a preceding section, included only in the
additional prerequisite column.

| Distinct lines within scope | Statements | Build | Use | Inline controls | Local sum | With selected prerequisites |
|---|---:|---:|---:|---:|---:|---:|
| Loop specialized | 545 | 64 | 236 | 17 | 862 | 1487 |
| Loop shared | 545 | 340 | 281 | 17 | 1183 | 1183 |
| Map specialized | 314 | 58 | 21 | 0 | 393 | 642 |
| Map shared | 356 | 288 | 21 | 0 | 665 | 882 |
| Replay specialized | 210 | 212 | 106 | 0 | 528 | 1617 |
| Replay shared | 210 | 881 | 194 | 0 | 1285 | 1358 |
| Union specialized | 1069 | 334 | 363 | 17 | 1783 | 3673 |
| Union shared | 1111 | 1466 | 496 | 17 | 3090 | 3307 |

The change in ordering illustrates the boundary problem. The specialized
hit and partial walk reuse `stopNonempty`, `firstJoint`, `secondJoint`
and `paidStop`. The specialized null result projects a whole prior parent
that also verifies the original and edited non-null branches. Its
additional charge includes all those lines. Both maps depend on the
specialized map producer. The added charges include the call site,
source maps and specialized destructor projection where used. They omit
other support such as general laws, source proofs, imported native programs
and most of transport. The shared arm additionally requires the 128-line,
1,613-token `Dependencies` module. The two audit files cost 437 and
1,817 tokens. The report also shows whole files for context, with
`JointModel` denoting the framework's `JointLoop`. These overlapping
figures cannot be added to the table as an end-to-end price.
The direct proof of `Holds.destroyStep` brings the whole `Binding` file
from 1,646 to 1,676 tokens. The selected regions and their prices are
unchanged. The timing records still refer to the original runs.

## Repeated obligations and invalidations

* Three advances and two stops are local to their loop occurrences.
  Both arms write three charge and seven ownership projections in
  the positive routes. The shared arm also writes two remaining-state
  and four stop projections. The partial proof keeps the first deletion,
  second deletion and survivor distinct despite equal advance payments.
* Each shared map repeats the original position, field and body proof
  with the binding replaced. Each still writes 17 reflexivity terms.
  The two edit proofs repeat nine count lines exactly and 24 null-arm
  lines after four local name substitutions.
* Count uses three site and two policy positions. Reset uses two calls,
  one layout, two sites and one policy. Counting reset in dispatch and
  teardown gives 17 requested positions across 11 plan leaves. Both
  shared reset roots use the same `B.reads`. Both rely on the two-line
  `sourceB` also used in mapping. Deduplicating the producers removes
  11 repeated lines or 236 tokens from the sum of the shared build
  entries. The specialized arm already reuses `ShiftTest.mapB.source`.
  The additional prerequisite entries overlap by 281 specialized and
  146 shared tokens. These are source overlaps, with no evidence of
  fewer kernel reductions.
* B's five positive `sourceB` references are in the map, capture,
  dispatch refresh, dispatch binding and teardown refresh. The identity
  audit checks both original readers and a second pair built from a
  distinct declaration. Crossing the pairs fails in both directions
  despite five matching theorem bodies after renaming.

| Invalidated input | Reader | Specialized tokens | Shared tokens |
|---|---|---:|---:|
| One B destructor body changed to skip | Map | 71 | 81 |
| Same B change | Reset replay | 74 | 92 |
| Missing lookup in A becomes present in AB | Replay | 136 | 528 |

The first two rows use [independent specialized proofs](../../../../tests/framework/edits/SharedIdentityDirect.lean)
and the same model change at function 1. The third includes the absence
plan on the specialized side and the construction and rejection of the
replay role on the shared side. The focus still matches. These are three
paired rejections of two changes. The report keeps controls for missing
loop support, crossed transitions, field alias, lost delete, policy drift,
changed hit, lost absence and the separate copy outside that table.
For example, the policy proofs have different conclusions.

## Recorded development costs

[times.json](times.json) gives wall and process CPU centiseconds,
peak KiB and raw timing and output digests for the matching development
modules. With the original receipt directory available, append
`--evidence "$evidence"` to the reader to recheck the snapshots, scope,
logs and measurements under `shared-01`, `shared-loop-01` and
`shared-identity-01`. The source-only report uses the pinned observations.

One-thread elaboration took 1.30 s for Direct, 2.48 s for SharedLoops,
5.73 s for Shared and 1.84 s for SharedAudit. Named checking took
0.98 s for Direct alone and 3.68 s for Dependencies, Shared, SharedLoops
and SharedAudit together. The additional identity controls took 0.62 s,
1.93 s and 4.70 s for specialized, copy with absence and audit, with
3.04 s for joint checking. The two audits each compared ten pairs.

Earlier sources include a failed ambiguous comparison, a 2.56 s failed
partial proof with a free variable under `decide`, and a 1.80 s audit
that logged placeholders instead of names. They are excluded from
the current-source observations. There is no construction timer for
the record engine, no separate map and replay timers and no per-root
checker costs. Imports were already available, and the direct replay
omits the imported map and reset parent. No native freshness, paired
trial, freeze, persistent reuse or acceptance credit follows.
