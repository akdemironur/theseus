# Comparing loop construction and branch proofs

The [controller](b1_traversal.py) chooses one proof for each of 36
public comparisons. Inspect the selected commands, proof dependencies
and synthetic controls from the project root.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_traversal.py" -v
python3 -IB -W error "$v/test_b1_resolver_public.py" -v
```

The [resolver](b1_resolver.md) requires 17 ordering edges within
each row. Every job owns one observation. Its final replay command
identifies a larger sequence of steps. No promotion is included.

## Loop construction

Six methods per case prove the same [scan, clear or partial drain](joint.md)
operation. The projector keeps the selected derivation. It removes
sibling implementations from that choice and checks proof dependencies.
For partial drain the witness uses a later completion of `drainUntil`.
Shared execution witnesses are controls. They do not establish six
independent executions per case.

All methods preserve the final guard payment and the indexed
ownership update. Controls include stale generations with identical
cost, an extra final slot and a missing deletion record for a node
inside the released segment. A different endpoint or a lost suffix
also fails the partial drain check.

## Combining branches

The nine [iterator](mix-iterator.md) routes preserve both pointer
outcomes. The nine [owner](mix-owner.md) routes retain the open
contract at result 27, all three reads and the short circuits.
Each arm has an audit of its original type, import set, required
dependencies and forbidden results. Installer and reference proofs
come after the selected proof. Controls reject a missing branch and
a corrupted index or pointee. The join rule applies to the proved
continuation. It does not merge arbitrary execution paths.

## Size of the root and its supporting proofs

For the iterator the typed join reduces the root from 71,523 expanded
nodes to 351. The corresponding module totals fall from 459,818 to
309,793. For the owner, the root shrinks slightly but the module total
rises from 64,889 to 114,891. It pays for an additional module containing
the gate proofs. Partial drain also illustrates why the choice of unit
matters. Its separate and joint proofs differ by only 59 expanded nodes
across the selected modules.

[Terms.lean](stress/Terms.lean) reads compiled declarations.
`Root` counts the expanded theorem body. `Local` includes the root
and every other body in the selected primary proof modules, including
helper declarations and definitions. Distinct counts use binder-aware
syntactic identity and restart at each declaration. The table counts
139 module occurrences. It excludes types, generated translations,
SDK code, `KernelDeps` and subsequent audit modules. The totals include
unused declarations within each selected module. They measure syntax,
so they cannot establish checking time or memory savings.

| Case | Arm | Modules | Root | Root distinct | Local | Local distinct |
|---|---|---:|---:|---:|---:|---:|
| scan | manual-plan | 3 | 123 | 96 | 430,092 | 44,301 |
| scan | constructor | 3 | 123 | 96 | 408,720 | 35,896 |
| scan | separate | 2 | 93 | 79 | 270,469 | 27,547 |
| scan | joint | 2 | 177 | 138 | 270,451 | 27,551 |
| scan | hand-cost | 2 | 198 | 130 | 364,827 | 31,966 |
| scan | hand-ownership | 2 | 131 | 94 | 314,475 | 31,526 |
| drain | manual-plan | 3 | 119 | 88 | 410,077 | 43,391 |
| drain | constructor | 3 | 119 | 88 | 388,705 | 34,986 |
| drain | separate | 2 | 95 | 74 | 269,677 | 28,154 |
| drain | joint | 2 | 13 | 13 | 269,520 | 28,041 |
| drain | hand-cost | 2 | 198 | 122 | 365,847 | 31,630 |
| drain | hand-ownership | 2 | 129 | 87 | 292,648 | 31,557 |
| partial | manual-plan | 6 | 89 | 65 | 871,958 | 88,623 |
| partial | constructor | 6 | 89 | 65 | 850,586 | 80,218 |
| partial | separate | 5 | 61 | 49 | 675,900 | 71,601 |
| partial | joint | 5 | 201 | 147 | 675,959 | 71,646 |
| partial | hand-cost | 5 | 149 | 74 | 822,897 | 76,210 |
| partial | hand-ownership | 5 | 101 | 63 | 703,689 | 75,632 |
| iterator | eager | 6 | 71,523 | 4,892 | 459,818 | 37,447 |
| iterator | direct-replay | 6 | 71,523 | 4,892 | 459,818 | 37,447 |
| iterator | structural | 7 | 71,523 | 4,892 | 460,802 | 37,810 |
| iterator | normalized | 6 | 71,523 | 4,892 | 459,818 | 37,447 |
| iterator | named-tail | 5 | 36,927 | 3,154 | 346,398 | 31,861 |
| iterator | typed-join | 5 | 351 | 280 | 309,793 | 28,959 |
| iterator | structural-normalized | 7 | 71,523 | 4,892 | 460,802 | 37,810 |
| iterator | normalized-join | 5 | 351 | 280 | 309,793 | 28,959 |
| iterator | all | 6 | 351 | 280 | 310,777 | 29,322 |
| owner-gate | eager | 2 | 30,891 | 1,194 | 64,889 | 4,881 |
| owner-gate | direct-replay | 2 | 30,891 | 1,194 | 64,889 | 4,881 |
| owner-gate | structural | 3 | 30,891 | 1,194 | 66,656 | 5,695 |
| owner-gate | normalized | 2 | 30,891 | 1,194 | 64,889 | 4,881 |
| owner-gate | named-tail | 4 | 29,463 | 1,181 | 147,757 | 18,364 |
| owner-gate | typed-join | 3 | 29,463 | 1,181 | 114,891 | 13,069 |
| owner-gate | structural-normalized | 3 | 30,891 | 1,194 | 66,656 | 5,695 |
| owner-gate | normalized-join | 3 | 29,463 | 1,181 | 114,891 | 13,069 |
| owner-gate | all | 4 | 29,463 | 1,181 | 116,658 | 13,883 |

## Development evidence and remaining charges

The 36 plans required 181 projected module occurrences. Matching
module names, source bytes, import order and local dependencies gave
112 distinct checks. All 112 elaborations and named kernel checks
passed over prepared dependencies. The 36 terminal audits printed
386 assumption reports for 78 distinct names. The controller recovered
the same projections and controls. A separate observer read the
139 primary module occurrences in one batch, then `term_report`
checked each ordered group and reconciled root and other body counts.

For a supervised comparison use `approved` with the reviewed plan,
`produce` on each authorized index and `check` on the ordered stamps.
The expected 737 stages include 521 compiles, 72 import checks, 36 term
measurements, 72 kernel commands and 36 importer commands. The reader
charges repeated work in full and reports a separate source union.
It accounts for preparation once within this group. Setup shared with
other groups still needs reconciliation. Owner clocks may nest. Iterator
and loop proofs lack independent search-only timings. The development
proofs do not supply this supervised comparison.
