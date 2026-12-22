# Loop cleanup and recovery clients

## Changing two proof choices

[Loop projections](b1_loop_cleanup.py) change the traversal proof, the
finalizer proof or both. Each preserves the same consumer and failure
continuations. The input module includes the local definitions, adapters,
consumer and requested reports. Each cell gives its token count followed
by the full source charge for this slot.

| Operation | Direct | Inferred traversal | Composed cleanup | Both |
|---|---:|---:|---:|---:|
| Mini growth | 6088 / 993662 | 7533 / 995106 | 5864 / 993452 | 7309 / 994892 |
| Partial drain | 2391 / 687711 | 2408 / 687730 | 3501 / 688531 | 3518 / 688546 |

In growth the traversal adapter expands from 32 to 1477 tokens and the
cleanup adapter shrinks from 265 to 41. The selected operation reaches
both failing continuations and the caller returning 42. The shortfall
proof specializes the refusal at that cut. In drain the corresponding
counts are 29 to 46 and 828 to 1938. The three invocation witnesses
cover early stop with a positive rank, full drain and empty input.
The negative controls cover missing resources, a lost action and
an incorrect fee. The partial witnesses are at the method boundary.

## Changing the client proof

[Recovery projections](b1_recovery.py) compare the same open judgment
before provider installation. The audit rejects a dependency on private
proofs or later witnesses and checks that the intended public facts occur.
Each pair installs the same proof. The table separates its charge from
the two open-module counts. The last column includes each installation
once in its respective slot.

| Case | Explicit | Public | Link | Full totals, explicit / public |
|---|---:|---:|---:|---:|
| Growth | 360 | 63 | 64 | 986033 / 985724 |
| Guard | 277 | 135 | 456 | 600299 / 600159 |
| Placement | 1881 | 1941 | 1070 | 590222 / 590279 |
| Unique B | 1300 | 1329 | 488 | 635165 / 635198 |

The public client saves input in growth and Guard. Factoring the two
framed reads or ownership movements into a public lemma costs more
inside the measured module. There is no uniform saving.

* Growth recovers and reuses the owner through return 42.
* Guard derives the event and both outcomes 38 and 193. It also rules
  out a wrong recovery history.
* Placement checks both operand orders, the 41-over-41 alias example,
  the preserved 7 and return 48. Failed initialization, rejection of
  stale reads and retry ending in 42 are separate Lean examples. The
  reader requires all four equations and all four match congruences
  of `Logic.resume` shared by `RenewCancel` and `RecoveryInput`.
* Unique B checks the result 20, destructor trace, ownership cuts and
  42 in-bounds tombstones. Unique A is shared support.

## Scope

All 58 projected modules passed elaboration and named kernel replay
with 280 assumption reports under Lean 4.37.1. The targeted checks used
prepared imports, one thread, a 235 s limit and 12,500,000 KiB per child.
The successful commands took 207.64 s with 57.88 s spent on replay.
These figures exclude preparation, translation and failed attempts.
The placement probe compared the prepared translation with its source
registration. The full driver requests a native write and readback.
Full charges include shared dependencies, archived sources, generated
files and tooling per slot. The totals overlap. These development checks
give no acceptance timing or default decision.

Exercise the [reader tests](test_b1_lifetime.py) from the repository root.

```sh
python3 -IB -W error verification/deterministic/test_b1_lifetime.py -v
```
