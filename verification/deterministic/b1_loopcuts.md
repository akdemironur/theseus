# Traversal and proof reconstruction

Each [projection](b1_loopcuts.py) selects one positive compilation.
Separate modules check clients, controls, dependency closure and proof
sizes. The reader checks signatures and counts each occurrence of a
subexpression, with a separate count of distinct expressions at each
reported root. The counts include generated helpers where measured.
They do not estimate process memory.

## Traversal

[Three routes](b1_physical.py) per operation use `VC.Plan.run`,
`SeparateLoop.combine` or `Physical.Checked` with the actual imported
source and local effects. The manual and constructor cases share
the effect laws. The inferred partial case uses a shared release
effect. The operations keep the supplied annotations. Some proofs also
occur in the [joint comparison](b1_traversal.md).

Each cell lists positive module tokens, then positive tokens including
projected support. Counts exclude comments.

| Subject | Manual | Constructor | Inferred | Full totals in the same order |
|---|---:|---:|---:|---|
| Scan | 1447 / 5574 | 100 / 4227 | 580 / 5654 | 639397 / 639413 / 641264 |
| Drain | 1453 / 6526 | 106 / 5179 | 657 / 6468 | 474084 / 474100 / 475586 |
| Partial | 1432 / 12405 | 85 / 11058 | 609 / 13769 | 463898 / 463916 / 468340 |

The constructor minimizes the first two counts. The manual route has
slightly lower full totals. Inference lengthens the expanded selected
proofs. The two explicit scan roots each have 123 occurrences against
11,852 for the inferred scan. The corresponding drain counts are 119
and 14,977, and the partial counts are 89 and 21,628.

Each route recovers the universal invocation. Scan links to the committed
cursor and drain links to the list program. Drain also checks traversal
in both the live and destroying phases. The inferred traversal adapter
uses exact charge and frame size to recover `SeparateLoop.Run`. The
partial fixture exercises empty, full and early exits with the retained
frame. These are operation and link judgments. The controls check actual
and neighboring selections and use common examples for missing progress,
lost support, an unpaid final test, failed preservation and conflicting
entries. The latter are shared fixtures across the three operations.

## Reconstruction

[Four matched pairs](b1_plan.py) check seven eager signatures. Each
replay emits its instruction tree with `cpp_recipe?` downstream. The
reader verifies every position and arity against the expected preorder.
`prefixStore`, `restoreRange` and `lendRange` have 3, 3 and 2 nodes.
`pointeeStore` has 3 including one explicit `by_hand` proof. The call,
traversal and clear proofs have 5, 4 and 6 nodes. That gives 26 positions
with one manual leaf. The preview does not count as another proof.

| Subject | Eager | Direct replay | Full totals in the same order |
|---|---:|---:|---|
| Borrow | 342 / 1127 | 816 / 974 | 444159 / 444348 |
| Owned | 260 / 925 | 534 / 692 | 442483 / 442361 |
| Scan | 577 / 3053 | 696 / 3172 | 513845 / 515096 |
| Drain | 1257 / 4804 | 1431 / 4978 | 482984 / 485763 |

Including projected support, the two spatial cases shrink. Only the owned
case also shrinks under full pricing. Scan and traversal have identical
expanded root counts in each pair, 11,712 and 15,529 respectively.
Each operation has a changed-target rollback check. Range restoration adds
two rejected branches. Shared controls include malformed, stale, ill-typed
and truncated scripts and reordered discharges.

## Evidence

```sh
python3 -IB -W error verification/deterministic/test_b1_loopcuts.py -v
```

Six static tests check the graphs, selected routes, prices and mutated
reports. The [resolver](b1_resolver.md) binds the recipes. They use
source-bound translations of Search, IntList and the partial list.
Across 17 projections, 134 generated modules elaborated and passed named
kernel replay with 181 ordered assumption reports. The focused checks
used Lean 4.37.1, one thread, prepared dependencies, 235 s and
12,500,000 KiB per child. Selected commands took 305.84 s including
131.73 s for replay. No separate translation or support preparation time
is included. Full token totals charge the dependency roster, sources,
tooling and downstream modules in each slot. The rosters overlap.
These measurements carry no acceptance or default-selection credit.
