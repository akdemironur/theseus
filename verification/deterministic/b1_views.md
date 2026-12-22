# Views and operation selection

The [views controller](b1_views.py) and [interaction controller](b1_matcher_adapter.py)
select one positive source, then check controls and an audit separately.
The application charge counts comment-stripped tokens in the positive
module, including its reports. The complete prices charge common source
files and support in each arm. They describe separate recipes and overlap.

## Installed views

Each of the three installations per case supplies a representation, an
equality to the canonical representation and an operation interface at
the selected representation. `ViewArm.canonical` recovers the original
interface. Queue preserves `CertifiedSpec` and projects its sequential
operations. Unique and IntList retain `Spec`. The open clients take that
interface. Linking the implementation gives `VerifiedMain` and excludes
exceptional returns. Queue returns 0 and 20, Unique 42 and 20, and reversal 42.

| Provider | Handwritten | Bundle | Generated | Description and laws in the same order |
|---|---:|---:|---:|---:|
| Queue | 503 | 464 | 1879 | 85 / 40 / 1468 |
| Unique | 535 | 581 | 1701 | 129 / 175 / 1308 |
| Reverse | 554 | 563 | 1480 | 157 / 174 / 1104 |

Generated descriptions were the largest in all three cases. Installation
and client code stayed at 359 tokens for Queue and 355 for Unique. Reversal
uses 356, 354 and 354 respectively. Imports account for the remainder.
These projections measure a different scope from the [two-client
inventory](view-cost/README.md).

Bundles expose a wrapped buffer, a handle with member ticket and pointer
cell, or a linked segment. Generated descriptions include validity laws.
Queue and Unique use their shared method providers. Reversal selects its
ordinary case in the handwritten proof and `ChainView.reverseDerived` in
the other two. The audit excludes the competing case and completed chain
dispatchers. Some imports contain entire examples. The dependency check
examines which proofs the selected result uses. Shared negative proofs
cover overlap, phase, stale generation, garbage and duplicate ownership,
with additional tests for allocation, self-move, cycles and shared children.

## Interaction

Each positive module contains one extraction, one method, two clients
and their two observations. The settings independently vary extraction
by spatial matching and use of the public operation adapter.

| Method | Direct | Matcher | Adapter | Both | Full totals in the same order |
|---|---:|---:|---:|---:|---|
| Queue Pop | 1648 | 1640 | 1653 | 1645 | 593558 / 593550 / 593563 / 593555 |
| Unique Assign | 1464 | 1449 | 1469 | 1454 | 612093 / 612078 / 612098 / 612083 |

Extraction falls from 30 to 22 and from 50 to 35 tokens respectively.
The operation selection adds five in both cases. The marginal differences
are additive here. Unique keeps the `Automatic.Complete` observations
20 and 47. Both settings import the relevant refinement. The audit checks
six types and excludes inactive proof routes. Only the matching arms may
emit the exact [spatial plan](development/matching.py) during the positive
step. Missing permission, an incompatible adapter and a changed result
are checked separately. The rejecting matcher test also runs downstream
of the direct proofs.

## Checks

```sh
python3 -IB -W error verification/deterministic/test_b1_views.py -v
```

Six process-free tests check the controller, cost splits and rejection
of altered records. The [resolver](b1_resolver.md) binds the complete
source and command inventory. A focused Lean 4.37.1 check with prepared
imports, one thread, 235 s and 12,500,000 KiB per child elaborated 51
projected modules and replayed all 51 by name. The reader checked 292
assumption reports. The first proof passed before the development reader
was separated from the complete compilation-log check. Its original logs
are included. Across 17 cases, elaboration and replay took 169.47 s including
50.08 s for replay. These observations exclude building support, establish
no individual tactic timing and give no acceptance or default-selection credit.
