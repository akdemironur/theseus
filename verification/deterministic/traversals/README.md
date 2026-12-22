# Authored work in three public traversal proofs

The [joint proof](../joint.md) and [independent passes](../separate.md)
have nearly the same application cost on these sources. The separate
proofs use 56 fewer tokens across three open operations, with identical
physical line counts. The difference disappears when charging whole
files. These are static source counts for the Phase 3 development cases.
They provide no automatic, performance, panel or transfer credit.

## Matched open operations

The four rows use the public roots in
[Separate](../../../tests/framework/partial/Separate.lean), under
`Theseus.Tests.Separate.{Scan,Drain,Partial}`. They share the model,
invariant, mathematical result and primitive laws. Scan returns the
object iterator result and the borrowed resources. Drain offers
`IntList.clear` on an ordinary continuation. Partial returns the suffix
and borrowed integer after releasing the consumed prefix. The allowed
terminal test on a nonempty suffix spends one slot. The partial invocation
includes the receiver in its total of twice the prefix length plus two.

Each operation cell gives mechanical and authored tokens, **M / U**.
The last two columns show the deduplicated union. Standalone cells
overlap and must not be added.

| Route | Scan | Drain | Partial | Union tokens M / U | Union lines M / U |
|---|---:|---:|---:|---:|---:|
| `joint` | 2,432 / 2,875 | 3,865 / 4,260 | 6,511 / 7,766 | 11,703 / 13,522 | 905 / 1,034 |
| `independent` | 2,372 / 2,815 | 3,924 / 4,319 | 6,456 / 7,711 | 11,647 / 13,466 | 905 / 1,034 |
| `handCost` | 2,748 / 3,191 | 4,238 / 4,633 | 6,792 / 8,047 | 12,673 / 14,492 | 986 / 1,115 |
| `handOwnership` | 3,037 / 3,480 | 4,496 / 4,891 | 7,121 / 8,376 | 12,995 / 14,814 | 1,009 / 1,138 |

* The four-way intersection costs 10,071 M and 11,890 U. The joint
  route then pays 1,554 tokens for the three original operation proofs
  and 78 for the selectors. The independent route pays 1,493 for the
  three `realize` proofs and 83 for its selectors. Thus the 56-token
  difference comes from packaging the open operations. It does not
  measure work inside Lean.
* Independent derivation computes the balance and terminal payment
  from the decision. Its resource pass composes changes on a supplied
  path. Joint derivation threads the same move, public memory and
  remaining suffix through both calculations. The guard/body execution,
  stable answer, progress, update, layout and release laws still cost
  authored work. Replacing the numeric pass adds 846 proof tokens, 109
  for context and 71 more for selectors. Replacing the ownership pass
  adds 943 proof tokens, 277 for the shared `manualStop`, 109 for
  context and 19 more for selectors. Each replacement retains the other
  pass. Neither is a fully manual Plan baseline.
* Adding scan, drain, partial in that order costs 2,875, 4,165 and
  6,482 U for joint. In reverse order it costs 7,766, 2,976 and 2,780.
  The independent figures are 2,815, 4,224 and 6,427, or 7,711, 3,035
  and 2,720 in reverse. The reader checks all six orders for every
  route. A helper is paid by its first user in each order.

## What the meter charges

[Ranges](ranges.tsv) partition each listed application file completely.
A stem is relative to `tests/framework` with the `.lean` suffix omitted.
The first interval starts at 1. Each subsequent interval starts after the
previous inclusive end for that file. Blank lines and comments belong to
the indicated physical interval. These are reviewed source spans, including
local setup. They are not computed from a kernel dependency closure.

The [panel policy](../panel/README.md) uses the pinned
[lexical meter](../../../scripts/framework_measure.py). Its `effort`
unions physical path and line identities before counting. It removes
comments and charges Unicode word runs and individual nonspace symbols,
including quoted payloads. M is proof, adapter and hint. U adds model,
representation, invariant, spec and domain lemma. A theorem including
its type is charged as proof unless it is a named specification,
mathematical lemma or adapter. Setup includes imports, local instances,
variables and namespaces. Local options are hints. All measured proof
spans are Lean. The component column identifies mathematics, physical
effects, adapters, control proofs and other input separately.

* `all` charges every applicable route. `list` covers drain and partial.
  Both pay for the concrete store and removal, [drain](../../../tests/framework/JointDrain.lean)
  model needed in the exchange type, old-block preservation, presence
  and exchange. The union pays once. Scan pays for its own
  [object-mode laws](../../../tests/framework/JointLoop.lean).
  Partial also pays for [Local](../../../tests/framework/partial/Local.lean),
  [Model](../../../tests/framework/partial/Model.lean) and
  [Check](../../../tests/framework/partial/Check.lean), including field
  selection and layout checks even when absent from a final term.
  Entry, return, initial room and endpoint projection stay charged.
* `matched` covers the four rows. `split` covers the independent route
  and its two ablations. `hand` selects the ablations. The original
  operation declarations are charged to joint. The other three routes
  use `realize` and pay for that declaration instead. Each row includes
  its exact selector and all applicable top-level context, including
  the imports at the head of Separate. The scan and partial `Target`
  declarations cost 327 specification tokens. Drain uses the existing
  `Offers` contract.
* Reclassifying the recurrence and partition lemmas as proof adds 466 M
  to each row, with U unchanged. Reclassifying every nonmechanical input
  as proof would add 1,819 M to each. The ordering survives these
  choices, but depends on the source boundary.

## Physical extension and sensitivity

The direct joint roots are `JointSearch.invoke`, `JointDrain.clear` and
`JointPartial.drainUntil` under `Theseus.Tests`. Dropping only the
comparison module from the joint spans gives the direct row below.
[PhysicalCalls](../../../tests/framework/PhysicalCalls.lean) has an
`inferred` theorem in each of those namespaces. It derives additional
edit information and projects back to the open operation. Its route
pays for its own operation proof, the joint inputs, finite tables and
their verification. It includes 892 edit-table tokens and 2,744 tokens
of edit proofs. Partial reuses the non-table test and deletion machinery
in PhysicalDrain. These additions increase source burden.

| Route | Selected tokens M / U | Whole selected files M / U | Whole bounded imports M / U | Engine tokens |
|---|---:|---:|---:|---:|
| Direct joint | 11,492 / 12,984 | 12,507 / 13,999 | 12,507 / 13,999 | 5,825 |
| Each of the four matched routes | See above | 18,301 / 20,120 | 20,900 / 22,719 | 9,422 |
| Physical extension | 15,799 / 17,291 | 20,791 / 22,283 | 20,791 / 22,283 | 13,118 |

Whole selected files include the other proofs and checks in the same
files. Whole bounded imports also follow simple import lines among the
listed files. Separate imports Witness and KernelDeps, adding 2,599 U
to each matched route. Each whole import union includes the same
1,119 lines and 12,146 tokens of generated partial native data, kept
outside M and U. The accompanying C++ header is 54 lines and 309 tokens.
A single route's import set can contain unused applications.

The engine column counts whole imported modules among JointLoop (5,825),
SeparateLoop (3,597), Physical (4,087) and PhysicalWalk (3,206).
The [additional progress lemmas](../owned-progress.md) in PhysicalWalk
add 1,115 tokens to this whole-module charge. The operation intervals
are unchanged.
The joint comparison wrapper also imports SeparateLoop. These
16,715 tokens on 1,338 lines remain visible without any approved
shared-code discount. Charging all reached engine text in addition
to whole bounded application imports would give 19,824 authored
tokens for direct joint, 32,141 for each matched row and 35,401
for physical.

## Supplemental ledger and limits

A dash in the range table excludes a span from the primary open
operation comparison. It stays in its own group and in any applicable
whole-file sensitivity. There are 23,390 U across all five selected
routes combined. Distinct copies in different files count separately.

| Additional in-scope application text | Authored lines | Authored tokens |
|---|---:|---:|
| Boundary and projection checks in operation modules | 185 | 2,805 |
| Drain traversal including the destroying phase | 37 | 581 |
| Physical prefix and frame projection | 96 | 1,116 |
| Witnesses, including concrete invocations | 239 | 3,430 |
| Negative and paired controls, including the ablation failures | 264 | 3,256 |
| Assumption and dependency audits, including KernelDeps | 205 | 1,868 |

These groups include the partial and physical control suites. The
new JointAudit is outside this inventory. All six groups together
with the selected routes give 2,837 lines and 36,446 U. The four
engine modules bring this bounded development total to 53,161 tokens
before generated data. There is no complete installation, historic
provider or client closure here. In particular, the Seek dictionary,
node laws, public library contracts, links and adequacy remain outside
the application slices. The [search.body side charges](../../cost-policy.json)
are recorded separately in `retainedSearch` at 29 lines and 318 M/U
for the frozen relocatable provider policy. Count them once in any
augmented scan union. The two whole side files total 83 lines and 830
tokens. This development comparison cannot replace the panel ledger.

[WhileSearch](../../../tests/framework/WhileSearch.lean) and
[WhileDrain](../../../tests/framework/WhileDrain.lean) supply separate
manual Plan context at 1,490 and 1,744 U for the entire files. They
close traversals. Neither includes the same whole invocation, and this
set has no manual partial Plan or distinct matched explicit constructor
route. These comparisons remain unavailable. The static reader cannot
verify proof dependencies, budgets, reconstruction, kernel replay,
operator coverage or the cost of recomputing erased facts.

## Readback

Run from the repository root with Python 3.10 or later. The output paths
below assume an existing external directory named by `out`. No Lean
job or prior run data is used.

```sh
set -eu
d=verification/deterministic/traversals
sha256sum -c "$d/inputs.sha256"
python3 -I -B "$d/count.py" > "$out/costs.json"
python3 -I -B "$d/test_count.py"
python3 -I -B "$d/count.py" --against "$out/costs.json" > /dev/null
```

In `costs`, `joint/partial` is a standalone operation.
`joint/partial/effects` is a component within it.
`joint/order/scan-drain-partial/partial` is the final marginal.
`joint/files` and `joint/imports` are the two whole-module sensitivities.
`inventory` adds the two historical fixtures to `development`.
The input hashes and range boundaries are review gates. Check edits
against the actual source before changing them.
