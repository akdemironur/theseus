# Prior shared code in the eleven applications

The [declaration inventory](../../../inventory.json) labels 127,795
tokens of the resolved applications as shared. This is a historical
label. The [review](historic.json) assigns each of those lines one
primary cost. The entire amount is charged. Of these tokens, **20,916**
occur in the expanded scope of just one task. Even the 28,031 reached
by all eleven tasks need separate evidence of actual reuse.

## Scope and classifications

The source hashes and line intervals come from the public inventory.
Of 100 files, 98 occur in the [resolved graph](closure.md).
96 are covered in full. In [Contracts](../../../../Theseus/Logic/Contracts.lean)
only lines 5, 7–16 and 18–19 belong to the selection. In
[Specs](../../../../Theseus/Logic/Specs.lean) only lines 12–14, 21–22,
49–51, 53–57 and 59–64 belong. Expanding to whole files would add 61
lines and 574 tokens, including material already charged elsewhere.
The ledger uses explicit inclusive ranges and [the same codes](support.md#review-and-scope)
as the new support files. For example `12-14:c 21-22:r` charges the
postcondition as specification and the canonical cell form as representation.

| Primary role | Lines | Tokens |
|---|---:|---:|
| Specification | 1,952 | 40,954 |
| Model | 194 | 2,537 |
| Representation | 628 | 7,810 |
| Invariant and ghost input | 40 | 431 |
| Domain facts | 158 | 1,948 |
| Proof | 4,983 | 63,204 |
| Adapter | 319 | 3,467 |
| Hint | 3 | 35 |
| Setup | 1,370 | 7,409 |
| Audit | 0 | 0 |
| Total | 9,647 | 127,795 |

The review separates signatures of public effect rules such as
[Added.trans](../../../../Theseus/Library/Added.lean) from their proofs.
Private helpers and mixed lines follow the
[statement convention](other_spans.md#review-conventions).
The array identities in [LocalRetire](../../../../Theseus/Library/LocalRetire.lean)
are domain facts. The release step is a machine proof. Building a
destruction instruction in [ScalarFields](../../../../Theseus/Library/ScalarFields.lean)
counts as adapter work. These are review judgments. The two readers check
the prices, partition and agreement with that review.

## Overlap

All five columns measure this supplement in lexical tokens. The last
two give the marginal handwritten amount charged to each task in the
listed order and in reverse order. Mechanical is a subset of authored.
Authored excludes setup and audit. Here all inputs are Lean.

| Task | Handwritten | Mechanical | Authored | Forward | Backward |
|---|---:|---:|---:|---:|---:|
| award | 97,195 | 49,348 | 91,661 | 97,195 | 0 |
| erase | 97,195 | 49,348 | 91,661 | 0 | 0 |
| reverse | 87,481 | 45,006 | 82,661 | 3,231 | 0 |
| queue | 103,140 | 51,525 | 97,396 | 3,598 | 0 |
| growth | 102,686 | 55,157 | 96,613 | 20,988 | 18,462 |
| unique | 97,195 | 49,348 | 91,661 | 0 | 0 |
| tree | 39,767 | 18,266 | 37,700 | 0 | 0 |
| failed-body | 35,272 | 15,403 | 33,277 | 0 | 0 |
| search | 79,227 | 38,610 | 75,044 | 2,783 | 6,193 |
| fifo | 72,127 | 34,306 | 68,510 | 0 | 5,945 |
| combined | 97,195 | 49,348 | 91,661 | 0 | 97,195 |
| Union | 127,795 | 66,706 | 120,386 | 127,795 | 127,795 |

The task sum is 908,480. Counting each line once with the
[previously priced union](support.md) yields 456,069 handwritten tokens,
including 269,498 mechanical and 415,229 authored. The [full line review](retained.md) covers the remaining
676,823 tokens in 57,062 lines across 697 files. Keeping
the 277,979 declaration-only, 1,490 traversal-only and 4,744 disputed
tokens separate reconciles all 1,417,105 unmarked Lean tokens. These
figures describe a source union. They do not establish user effort for a
new library, an automation score or a matched reduction.

## Check the review

Use `d` and `out` from the [previous calculation](support.md#check-the-review).
Keep history mode consistent across both calculations. In a source-only
export omit `--check-history` everywhere.

~~~sh
python3 -IB -W error "$d/historic.py" "$out/closure.json" "$out/categories.json" \
  "$out/support.json" --check-history > "$out/historic.json"
python3 -IB -W error "$d/test_historic.py" "$out/closure.json" "$out/categories.json" \
  "$out/support.json" "$out/historic.json" --check-history
~~~

The [reader](historic.py) reconstructs the previous charges and rejects
out-of-scope and overlapping lines. The [second reader](test_historic.py)
rebuilds the mask from the original inventory, reuses the lexical meter,
checks all 1,470 intervals and prices first consumers independently.
The controls cover missing lines, a gap filled across unselected source,
an overlap, an unknown code, a relabeling, changed bytes and double charging.
The report with history checking had SHA256
`34d270cba8ed27d583ef2381edbb1fbb9155143a95e0552f2b30a7f20708d3a1`.
