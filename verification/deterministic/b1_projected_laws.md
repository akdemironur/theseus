# Comparing algorithm and loop laws

## Algorithm instances

[One generator](b1_algorithm.py) supplies three proofs of each operation.
The reader bills the generated input module separately from support,
translations, links, audits, controls and tooling. Each cell gives that
module's tokens and then the full per-slot source charge.

| Operation | Specialized | Manual record | Checked schema |
|---|---:|---:|---:|
| First match | 155 / 552106 | 197 / 552160 | 159 / 552128 |
| Hit count | 1136 / 453466 | 1050 / 453367 | 228 / 452414 |

First match uses the same selected positions, operators and traversal.
The specialized case handles both modes directly. The manual case
builds the match record field by field. The checked case derives it
from the schema. All three supply the result for arbitrary linked
programs and the same three clients. Direct dispatch saves four
input tokens compared with the checked case.

Hit count specializes the body and operator evidence at four combinations
of signed or unsigned elements and raw or object iterators. In the manual
case a parametric dictionary costs 392 tokens and operator laws 485.
The checked dictionary uses 65 tokens. It resolves the declaration at
the call site, proves agreement and obtains the implementation rule.
All routes retain the open contract and a standalone application to A.

Each hit count route establishes the indexed rule at the operand and a
separate operational theorem using the selected provider. The latter
feeds four calls on one stack through cleanup. The link imports
`CountReached` for shared definitions. Its dependency audit excludes
the old completed proof, old four calls and fixture memories. The
independent operational witnesses share the original traversal and
provider. Their existing proofs receive no new execution credit.

## Loop facts

[The paired modules](b1_record_loop.py) rebuild the indexed loop
rule and apply it to the same open operation. One route projects local
step and stop facts. The other uses `Dependencies.advance` to carry
the occurrence, charge and ownership in one fact, then
`Dependencies.stop` at the terminating test. The audit excludes the
old operation, at-test theorem and rule. Each projection has a matched
local comparison and a control for missing support.

| Operation | Specialized | Shared |
|---|---:|---:|
| Scan | 1819 / 507598 | 1907 / 514956 |
| Drain | 1918 / 408148 | 2006 / 415401 |
| Partial drain | 1854 / 430787 | 1942 / 438290 |

All shared proofs spend 88 extra input tokens. Of those, 68 are in the
transition, 14 in the guard and loop, and six in imports. The extra
support increases all three full charges.

## Evidence

[The audit](b1_projected_laws.py) compares theorem types, checks required
and prohibited dependencies, reads module bodies, deliberately forbids
one required dependency and checks that the control fails for that
reason. It requires the exact list of markers and assumption reports.

Targeted development used Lean 4.37.1 with one thread and prepared
dependencies. Each child had 235 s and 12,500,000 KiB. The 48 projected
modules elaborated and passed named replay with 207 assumption reports.
The successful selected commands took 255.39 s including 74.01 s for
replay. The timings exclude earlier attempts, support preparation and
translation. Preparing count required the dictionary version with
assignment locations and the lifetime module importing `SegmentCut`.
The source bills overlap. There is no acceptance timing or default
decision here.

Run the [synthetic reader and mutation tests](test_b1_projected_laws.py)
from the project root.

```sh
python3 -IB -W error verification/deterministic/test_b1_projected_laws.py -v
```
