# A primary label for every Lean line in the public application graph

The eleven [application scopes](../README.md) together reach **1,057
handwritten Lean files and 45 generated files**. Each physical line
has one primary category. Counting every application separately would
give 5,699,859 handwritten tokens. The union costs 1,417,105. It includes
all selected modules in full, including unrelated declarations in those
files. No sharing discount applies.

This measures the source a reader encounters by following imports.
For example, a caller can import an entire library while using only one
operation. Use the [direct input prices](spans.md) for the portions
written at the individual sites. Neither calculation measures a matched
improvement or identifies the proof terms used at runtime.

## How to reproduce the table

Use `out` and `d` from the [prior shared review](historic.md#check-the-review).
Keep the history option consistent through the chain of source reports.

~~~sh
python3 -IB -W error "$d/retained.py" "$out/closure.json" "$out/categories.json" \
  "$out/support.json" "$out/historic.json" --check-history > "$out/union.json"
python3 -IB -W error "$d/test_retained.py" "$out/closure.json" "$out/categories.json" \
  "$out/support.json" "$out/historic.json" "$out/union.json" --check-history
~~~

The report with history checking had SHA256
`fce36ee1c5df6ae3cc19c42df68016dd8cfa897e4ecd88ba3cff1ae044fb3d7f`.
The [reader](retained.py) reopens the upstream records. The
[second reader](test_retained.py) derives the assignment per line and
uses the lexical span meter. It checks every interval, source hash,
category, directory group, total and first consumer. The controls change
a label without changing the number of lines, remove an interval, fill a
gap already charged elsewhere, overlap two ranges and charge a generated file.
Both readers share the public graph, source lexing and the review decisions.

## Assignment policy

1. Keep the direct review and additional uncontested lines from the
   [category study](categories.md). Continue to use the
   [new or modified support](support.md) and [historical](historic.md)
   prices on their disjoint ranges.
2. For 15,288 lines with only a [declaration charge](../../../inventory.py)
   keep that policy, including whole theorem declarations charged to proof.
   It accounts for 277,979 tokens. This convention can charge more
   mechanical work than splitting public signatures from their proofs.
3. On 301 lines with conflicting claims, use the more specific
   [view intervals](../../view-cost/sites.json). The inventory alternative
   adds 2,658 mechanical tokens and leaves authored tokens unchanged.
   Both sets of costs remain in the report.
4. The [new ledger](retained.json) adds explicit ranges for the remaining
   57,062 lines across 697 files. These are byte-identical to the same
   paths in the launch tree. Its final additional source is the 126-line
   [manual traversal](../../../../tests/framework/WhileSearch.lean).
   Separating setup, checks and statement from proof there gives 922
   mechanical and 1,347 authored tokens. Its original comparison charged
   1,144 and 1,490 respectively. The earlier arm retains those amounts.
5. Charge the 45 generated files separately using the whole-file prices
   from the [resolved graph](closure.md). The two excluded Lean paths and
   external packages stay outside the scope. C++ and Python are separate.

The new line ranges use the [same codes](support.md#review-and-scope)
as the earlier support review. Command boundaries guided the proposed
splits. Labels were reviewed by role. For example, machine data and
executable C++ semantics are model inputs, concrete memory layouts are
representation, and public rule statements are specification. Machine
proofs and mixed inline proofs count as proof. Tactic implementations,
source construction and bindings count as adapters. Separate pure
equations count as domain facts. Zero-token lines can follow an adjacent
declaration. The ledger fixes those choices. Agreement of the readers
checks the arithmetic and scope of the classification.

## Costs by category

| Category | Physical lines | Lexical tokens |
|---|---:|---:|
| Specification | 14,198 | 275,505 |
| Model | 6,224 | 72,496 |
| Representation | 3,664 | 48,809 |
| Invariant and ghost input | 941 | 12,820 |
| Domain facts | 3,342 | 40,014 |
| Proof | 51,729 | 727,982 |
| Adapter | 11,511 | 145,645 |
| Hint | 182 | 1,097 |
| Setup | 16,252 | 79,058 |
| Audit | 1,235 | 13,679 |
| Handwritten | 109,278 | 1,417,105 |
| Generated | 50,565 | 524,263 |
| All Lean | 159,843 | 1,941,368 |

Mechanical is proof, adapter and hint. Authored adds specification,
model, representation, invariant and domain. Setup and audit stay visible
in handwritten. In particular the full 3,016 tokens of the
[launcher](invoke_spans.md) are in setup. Including the entire launcher
as adapter work instead would add 3,016 to both mechanical and authored.

## Where the handwritten tokens occur

| Location | Handwritten | Mechanical | Authored |
|---|---:|---:|---:|
| Machine and root modules | 175,868 | 60,851 | 173,985 |
| Logic | 93,050 | 45,934 | 87,793 |
| Framework | 287,307 | 173,138 | 271,284 |
| Library | 584,719 | 420,190 | 546,579 |
| Applications | 102,831 | 65,790 | 94,572 |
| Test fixtures | 171,484 | 107,115 | 148,430 |
| Pair bindings | 1,846 | 1,706 | 1,725 |
| Union | 1,417,105 | 874,724 | 1,324,368 |

## Eleven expanded scopes

The first four amounts count whole files per task. Forward and backward
assign each handwritten file to its first consumer in the displayed
order and in reverse order. Both orders recover the same union. The JSON
also reports the narrower declared scopes before adding sources selected
by the line review. That union omits just the shared launcher.

| Task | Handwritten | Mechanical | Authored | Generated | Forward | Backward |
|---|---:|---:|---:|---:|---:|---:|
| award | 642,073 | 356,117 | 608,064 | 233,160 | 642,073 | 417 |
| erase | 723,317 | 405,112 | 684,698 | 287,062 | 81,661 | 28,230 |
| reverse | 518,794 | 291,474 | 493,213 | 61,950 | 170,407 | 180,058 |
| queue | 719,088 | 397,734 | 680,081 | 257,810 | 57,068 | 3,306 |
| growth | 608,331 | 353,167 | 576,101 | 77,634 | 360,617 | 338,825 |
| unique | 645,574 | 357,090 | 610,444 | 246,005 | 2,581 | 2,737 |
| tree | 224,664 | 87,274 | 218,555 | 13,698 | 7,089 | 7,089 |
| failed-body | 273,398 | 112,482 | 266,089 | 5,437 | 14,358 | 33,624 |
| search | 293,520 | 130,609 | 281,598 | 116,616 | 44,162 | 68,767 |
| fifo | 405,557 | 180,246 | 388,226 | 26,814 | 34,383 | 108,509 |
| combined | 645,543 | 357,178 | 610,070 | 233,160 | 2,706 | 645,543 |
| Union | 1,417,105 | 874,724 | 1,324,368 | 524,263 | 1,417,105 | 1,417,105 |
