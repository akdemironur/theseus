# Reviewed Lean intervals for eleven applications

Within the **86 files** named by the public evidence map, 25,234 tokens
are proof, adapters or hints. Another 13,284 tokens specify statements,
models, representations, invariants and domain lemmas. The remaining
12,428 cover setup and audits. The 50,946-token sum agrees with the
[whole-file inventory](README.md).

## How to check the counts

```sh
src=verification/deterministic/applications/costs
python3 -IB -W error "$src/spans.py"
python3 -IB -W error "$src/test_spans.py"
```

The [reader](spans.py) checks the current reviewed assignments for
[five invocation tasks](invoke_spans.md) and [six interactive tasks](other_spans.md).
It requires one primary category on every physical line of each selected
file, at least one role, a valid task assignment and all 182 original
anchors in their own tasks. It enforces the fixed Search side charges and
checks each task and the union against the original lexical meter.
The [tests](test_spans.py) also count whole files independently and
challenge membership, partition boundaries, attribution and overlap.

## Two scopes

**Evidence** uses every line of every file in the task's original
`evidence` field. The historical meter calls proof, adapter and hint
work M. Its U adds specification, model, representation, invariant and
domain lemmas. **All handwritten** adds setup and audit. It retains
application-specific helpers and work erased in proof terms.

**Assigned** uses only lines charged to the task in the two reviewed
maps. It covers 147 files in 1,303 intervals. In particular the five
invocation tasks include additional support and engine code, while the
six interactive tasks cover just their evidence files. The two scopes
overlap. The additional 61 files bring the assigned union to 62,509 M,
92,525 meter U, 112,669 handwritten and 30,858 generated tokens. The
maps include controls and earlier proofs. They do not estimate the cost
of a single new implementation.

| Task | Evidence M | Evidence U | Evidence handwritten | Assigned handwritten | Added forward | Added backward | C++ |
|---|---:|---:|---:|---:|---:|---:|---:|
| award | 460 | 619 | 1,205 | 5,360 | 5,360 | 800 | 55 |
| erase | 798 | 1,211 | 2,218 | 6,974 | 2,414 | 2,645 | 104 |
| reverse | 4,307 | 5,382 | 6,815 | 6,815 | 6,815 | 6,815 | 329 |
| queue | 842 | 1,230 | 2,055 | 19,792 | 15,463 | 14,221 | 464 |
| growth | 3,533 | 5,602 | 6,683 | 6,683 | 6,683 | 6,683 | 1,268 |
| unique | 613 | 955 | 1,868 | 24,228 | 18,657 | 21,234 | 383 |
| tree | 1,747 | 2,244 | 3,084 | 3,084 | 3,084 | 3,084 | 217 |
| failed-body | 2,260 | 3,376 | 4,208 | 4,208 | 4,208 | 4,208 | 154 |
| search | 2,561 | 3,737 | 5,521 | 5,521 | 5,521 | 5,521 | 649 |
| fifo | 4,070 | 8,475 | 10,321 | 10,321 | 10,321 | 10,321 | 387 |
| combined | 5,354 | 7,280 | 9,374 | 37,137 | 34,143 | 37,137 | 619 |
| Union | 25,234 | 38,518 | 50,946 | 112,669 | 112,669 | 112,669 | 4,486 |

Forward and backward charge new path and line pairs in the order shown
and its reverse. For example the marginal assigned handwritten cost of
award falls to 800 when earlier tasks have paid for common support.
No occurrence is discounted as reusable work solely on this basis.
Role and task tags can overlap. Only deduplicated unions are additive
across these orders. `attributedEvidence` intersects the task's assigned
lines with the entire 86-file pool. A different row may cite the same file.

The C++ column counts 30 source and header files with 706 physical lines
including clients and controls. In this restricted evidence scope the
ratio is 5.625 mechanical tokens per C++ token and about 313 mechanical
lines per 100 C++ lines. These are descriptive ratios. Using the wider
application import closure, separating new links from old outcomes,
including external generation or charging the new diagnostic experiments
would change the denominator or numerator. Complete matched effort and
performance comparisons remain open.
