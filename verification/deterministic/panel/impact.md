# Source impact on the fixed public panel

The [frozen table](direct-v1.json) defines the comparison at `3ad4f14`.
The development projection at `d28713c` uses all 27 target entries,
including both links for Search. It prices every selected physical
line once within each scope. Each cost pair below is mechanical work M
and all handwritten work U, both in lexical tokens. The scopes overlap.

| Scope | Fixed M | Current M | Fixed U | Current U | Decrease in each |
|---|---:|---:|---:|---:|---:|
| 16 tasks, declarations | 302,768 | 301,828 | 335,946 | 335,006 | 940 |
| 16 tasks, whole replacement modules | 317,321 | 316,338 | 350,499 | 349,516 | 983 |
| All 21 tasks, declarations | 307,381 | 306,441 | 343,830 | 342,890 | 940 |
| All 21 tasks, whole replacement modules | 322,910 | 321,927 | 359,359 | 358,376 | 983 |

The 16-task declaration count comprises 17,142 M lines and 19,184 U
lines. Separately it includes 29,423 generated lines with 311,595 tokens.
The full common infrastructure charge for this comparison is 23,193
lines with 301,349 tokens. Other development additions outside the
matched closure are outside these totals.

## Sensitivity

The [recount](../b1_impact.py) requires strict savings under both
measures and both scopes in the same material families. Materiality
comes from the published selection. The [local eight-link study](reduction.md)
explains the individual changes. Its numbers reconcile with the full
unions in this projection.

| Role and family | Declaration M decrease | Whole-module M decrease |
|---|---:|---:|
| Body, Mini | 311 | 311 |
| Body, IntList | 169 | 169 |
| Body, Queue | 30 | 30 |
| Client, Ring | 113 | 156 |
| Client, Search | 317 | 317 |

The same decreases hold for U. Reclassifying adapters as proof or
counting all handwritten work as mechanical preserves these differences.
In the selected set, three other body families and three other client
families are unchanged. The median relative declaration saving across
the six body families is 0.123% and across the five client families
is 0%. The medians across the full nine and seven are both zero.

A second sensitivity charges the entire text of **every changed file**
among all loaded project modules and billed files. Seven changed application
files save 983 tokens. Mini's iteration adds 92 and its append saves 403.
The two other changes move segment lemmas from `Logic.Guard` to
`Logic.SegmentCut`. Their combined cost rises from 1,759 to 1,781 tokens.
Only `queue.body` reaches these files among the matched imports. Charging
the entire increase there leaves a saving of eight tokens for Queue and
961 across the nine files. A separate full review of tooling, registrations
and proof visibility is still required for a decision.

## Reproduction

Use the repository root with project modules compiled from those sources
and the two public historical Git objects available locally. The source
reader uses the inventory revision `8772193` only for historical file
membership and original specification bytes. The economic reference
is the frozen panel. The development command performs no historical build.

~~~sh
set -eu
d=$(mktemp -d)
s=verification/deterministic
python3 -IB "$s/panel/impact.py" --query > "$d/Query.lean"
LEAN_NUM_THREADS=1 lake env lean -j1 "$d/Query.lean" > "$d/terms.jsonl"
python3 -IB -W error "$s/panel/impact.py" --read "$d" > "$d/report.json"
python3 -IB -W error "$s/test_b1_impact.py" -v
~~~

The first development query exposed an obsolete dependency in Guard.
The current observation updates SegmentCut, Guard, FifoCleanup and
QueueParallel in an incremental object directory. The reader rejected
the old transcript on the Guard import. It accepted 995 project modules
and 15,731 declarations starting from 87 roots in the updated projection.
This checks direct project imports and charged bytes. A supplied object
with stale proof contents and unchanged imports still needs independent
build and replay evidence. The economic source thresholds pass in this
projection. They carry no execution, default selection or acceptance credit.
